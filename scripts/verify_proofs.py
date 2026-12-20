"""Recheck the enumerated declarations and the types of this project's challenge solutions."""
from pathlib import Path
import argparse
import json
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
REPORT = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])")
DECL = re.compile(r"^(?:public\s+)?theorem\s+([\w']+)\b(.*?)\s*:=\s*by\s+sorry\s*$", re.M | re.S)


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def text(name):
    return (ROOT / name).read_text(encoding="utf-8")


def parse_reports(data, expected):
    rows = REPORT.findall(data)
    need(expected and len(set(expected)) == len(expected), "Empty or repeated expected names")
    need([n for n, _ in rows] == expected, "Missing, repeated or reordered reports\n" + data)
    need(not REPORT.sub("", data).strip(), "Unexpected Lean diagnostic\n" + data)
    for name, ax in rows:
        entries = [a.strip() for a in ax.split(",")] if ax else []
        need(set(entries) <= ALLOWED and len(entries) == len(set(entries)), (name, entries))


def proposition(header):
    # The supported stubs use parenthesized or braced binders before the outer colon.
    depth = 0
    for i, char in enumerate(header):
        if char in "({[":
            depth += 1
        elif char in ")}]":
            depth -= 1
            need(depth >= 0, "Unbalanced binders")
        elif char == ":" and depth == 0:
            binders, result = header[:i].strip(), header[i+1:].strip()
            need(result, "Missing result type")
            return ("∀ " + binders + ", " if binders else "") + result
    raise ValueError("Missing outer colon in declaration")


def examples(stub, targets, solution_names):
    # Discard each template body. Lean must accept the actual proof at the entire
    # quantified specification, including any implicit parameters and premises.
    namespaces = re.findall(r"^namespace (\S+)\s*$", stub, re.M)
    need(len(namespaces) == 1, "Expected a single challenge namespace")
    namespace = namespaces[0]
    matches = list(DECL.finditer(stub))
    names = [namespace + "." + m[1] for m in matches]
    need(names == targets and len(matches) == len(solution_names) > 0, (names, targets))
    need(len(re.findall(r"^(?:public\s+)?theorem\s+", stub, re.M)) == len(matches), "Unsupported stub")
    body = ["set_option autoImplicit false", "namespace " + namespace]
    body += re.findall(r"^open [^\n]+", stub, re.M)
    for m, name in zip(matches, solution_names):
        # Some hypotheses occur only as input binders of the specification. Keep the linter change local to the generated example.
        body.append("set_option linter.unusedVariables false in\nexample : (" + proposition(m[2]) + ") := @_root_." + name)
    body.append("end " + namespace)
    return "\n".join(body)


def check_inputs():
    spec = json.loads(text("scripts/proof_inventory.json"))
    conf = json.loads(text("comparator.json"))
    pkg = tomllib.loads(text("lakefile.toml"))
    need(pkg["name"] == spec["module"] == conf["package"], "Package mismatch")
    need(conf["toolchain"] == spec["toolchain"] == text("lean-toolchain").strip(), "Toolchain mismatch")
    need(conf["permitted_axioms"] and set(conf["permitted_axioms"]) == ALLOWED, "Comparator policy changed")
    need(conf["challenge"] == "lean/Challenge.lean" and conf["solution"] == "lean/Solution.lean", "Path mismatch")
    need(conf["targets"] == spec["challenge"], "Challenge inventory changed")
    source = text("lean/Solution.lean")
    core = text(spec["module"] + "/VerifyAxioms.lean")
    declared = re.findall(r"^#print\s+axioms\s+(\S+)\s*$", core, re.M)
    need(declared == spec["core"], "Core audit list changed")
    cert = examples(text("lean/Challenge.lean"), conf["targets"], spec["solutions"])
    return spec, source + "\n" + cert + "\n"


def lean(source):
    return subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          cwd=ROOT, input=source, text=True, encoding="utf-8",
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def verify(spec, source):
    names = spec["core"] + spec["solutions"]
    # Report the exact targets first. A separate ill-typed example must fail
    # for the expected type reason, without relying on a missing import.
    result = lean(source + "".join("#print axioms " + n + "\n" for n in names))
    need(result.returncode == 0, result.stdout)
    parse_reports(result.stdout, names)
    negative = lean(source + "example : False := @_root_." + spec["solutions"][0] + "\n")
    need(negative.returncode != 0 and re.search("type mismatch", negative.stdout, re.I)
         and "False" in negative.stdout, "Wrong-type solution was not rejected as expected\n" + negative.stdout)
    print(result.stdout.strip())
    print("Checked", len(spec["core"]), "core reports and", len(spec["solutions"]),
          "solution types and reports. Wrong-type substitution rejected.")


def controls():
    row = "'Demo' depends on axioms: [propext,\n Quot.sound]"
    parse_reports(row, ["Demo"])
    parse_reports("'Demo' does not depend on any axioms", ["Demo"])
    for bad in ("", row + row, row.replace("Demo", "Other"), row.replace("propext", "sorryAx"),
                row.replace("propext", "Quot.sound"), row + "\nwarning", row.replace("propext", "extra")):
        try:
            parse_reports(bad, ["Demo"])
        except ValueError:
            continue
        raise RuntimeError("Invalid dependency report accepted")
    need(proposition(" {a : Nat} (h : a > 0) : a > 0") == "∀ {a : Nat} (h : a > 0), a > 0", "Binders")
    print("Rejected seven malformed dependency reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs-only", action="store_true", help="Skip Lean and check inventories only")
    args = parser.parse_args()
    controls()
    spec, source = check_inputs()
    if args.inputs_only:
        print("Inputs only. No proof checked.")
    else:
        verify(spec, source)
