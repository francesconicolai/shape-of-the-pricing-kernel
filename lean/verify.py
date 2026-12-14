"""Verify all Lean 4 files in ShapeOfPricingKernel with warnings-as-errors and axiom checks."""

from pathlib import Path
import concurrent.futures
import hashlib
import re
import subprocess

ROOT = Path(__file__).resolve().parent
SRC_DIR = ROOT / "ShapeOfPricingKernel"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_RE = re.compile(r"\b(sorry|admit|axiom|native_decide|unsafe)\b")


def check_file(lean_file: Path) -> tuple[int, str]:
    src = lean_file.read_text(encoding="utf8")
    ns_match = re.search(r"^namespace\s+([A-Za-z0-9_.]+)", src, re.M)
    prefix = ns_match.group(1) if ns_match else "Nicolai2026"
    names = re.findall(r"^theorem (\w+)", src, re.M)
    if not names:
        raise ValueError(f"{lean_file}: no theorems found")
    bad = FORBIDDEN_RE.search(src)
    if bad:
        raise ValueError(f"{lean_file}: forbidden token '{bad.group(0)}'")

    rel_file = lean_file.relative_to(ROOT)
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", str(rel_file)]
    result = subprocess.run(
        cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf8"
    )
    out = result.stdout
    if result.returncode:
        raise ValueError(f"{rel_file} failed:\n{out}")

    for name in names:
        pattern = (
            rf"^'{re.escape(prefix)}\.{re.escape(name)}' "
            r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$"
        )
        match = re.search(pattern, out, re.M)
        if not match:
            raise ValueError(f"{rel_file}: missing #print axioms for {prefix}.{name}\n{out}")
        if match.group(1):
            extra = set(match.group(1).split(", ")) - STANDARD_AXIOMS
            if extra:
                raise ValueError(f"{rel_file}: non-standard axioms {extra} in {prefix}.{name}")

    digest = hashlib.sha256(lean_file.read_bytes()).hexdigest()
    return len(names), f"{lean_file.name}   SHA256 {digest}\n{out}"


def main() -> int:
    files = sorted(SRC_DIR.glob("*.lean"))
    with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
        results = list(pool.map(check_file, files))
    version = subprocess.check_output(
        ["lake", "env", "lean", "--version"], cwd=ROOT, encoding="utf8"
    ).strip()
    total = sum(n for n, _ in results)
    line = f"PASS    {len(files)} files    {total} theorems"
    report = version + "\n" + line + "\n\n" + "\n".join(text for _, text in results)
    (ROOT / "verification.txt").write_text(report, encoding="utf8")
    print(line)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
