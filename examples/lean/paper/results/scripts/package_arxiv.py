"""Stage the manuscript and its checked supplementary material via make arxiv."""
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

ROOT = Path(__file__).resolve().parents[1]
FILES = {
    "main.tex": "paper/main.tex",
    "anc/README.txt": "paper/ancillary-readme.txt",
    "anc/lean-toolchain": "lean-toolchain",
    "anc/TactileLimits.lean": "lean/TactileLimits.lean",
    "anc/Threshold.lean": "lean/Threshold.lean",
    "anc/Intervals.lean": "lean/Intervals.lean",
    "anc/verify.py": "lean/verify.py",
    "anc/examples.py": "examples/examples.py",
    "anc/verification.txt": "build/verification.txt",
    "anc/examples.txt": "build/examples.txt",
}


def main():
    output = ROOT / "build" / "Tactile_Replanning_arXiv.zip"
    missing = [source for source in FILES.values() if not (ROOT / source).is_file()]
    if missing:
        raise SystemExit("Missing " + ", ".join(missing) + ". Run make arxiv from the project root.")
    with ZipFile(output, "w", compression=ZIP_DEFLATED) as archive:
        for member, source in FILES.items():
            archive.write(ROOT / source, arcname=member)
    print("Wrote", output.relative_to(ROOT))


if __name__ == "__main__":
    main()
