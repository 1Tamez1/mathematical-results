"""Check local references in the papers and verification records, offline.

This script checks destinations and numbering in source files. It does not
evaluate mathematical claims, compile the papers or run Lean.
"""
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def require(condition, source, message):
    if not condition:
        raise SystemExit(f"{source.relative_to(ROOT)}: {message}")


def check_markdown(source):
    text = source.read_text(encoding="utf-8")
    # Expressions such as B[f](k) occur in displayed and inline formulas.
    text = re.sub(r"^```.*?^```[ \t]*$|^\$\$[ \t]*$.*?^\$\$[ \t]*$", "", text, flags=re.M | re.S)
    text = re.sub(r"\$`.*?`\$", "", text, flags=re.S)
    links = declarations = 0
    for label, url in re.findall(r"\[([^\]\n]*)\]\(([^()\s]+)\)", text):
        ref = urlsplit(url)
        if ref.scheme or not ref.path:
            continue
        path = (source.parent / unquote(ref.path)).resolve()
        require(path.is_relative_to(ROOT) and path.exists(), source, f"missing {url}")
        links += 1
        if path.suffix == ".lean" and ref.fragment.startswith("L"):
            n = int(ref.fragment[1:])
            lines = path.read_text(encoding="utf-8").splitlines()
            require(1 <= n <= len(lines), source, f"invalid line number in {url}")
            if label.startswith("`"):
                name = label.strip("`").split(".")[-1]
                require(name in lines[n - 1], source, f"{label} absent at {url}")
                declarations += 1
    return links, declarations


def check_paper(source):
    text = source.read_text(encoding="utf-8")
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    require(len(labels) == len(set(labels)), source, "duplicate label")
    refs = set(re.findall(r"\\(?:eqref|ref|pageref|autoref)\{([^}]+)\}", text))
    missing = refs.difference(labels)
    require(not missing, source, f"unknown labels {sorted(missing)}")
    bib = set(re.findall(r"\\bibitem(?:\[[^]]*\])?\{([^}]+)\}", text))
    for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", text):
        for key in group.split(","):
            require(key.strip() in bib, source, f"unknown citation {key}")
    for filename in re.findall(r"\\suppnote\{([\w-]+)\}", text):
        note = source.parent.parent / "supplement" / (filename + ".md")
        require(note.is_file(), source, f"unknown supplement {filename}")


def main():
    files = [ROOT / "README.md"]
    papers = 0
    for package in sorted(RESULTS.iterdir()):
        if not package.is_dir() or package.name.startswith("."):
            continue
        files.extend([package / "README.md", package / "verification/line-check.md"])
        for index in ("DECLARATIONS.md", "verification/certificates/README.md"):
            if (package / index).exists():
                files.append(package / index)
        files.extend(sorted((package / "supplement").glob("*.md")))
        source = package / "manuscript/main.tex"
        if source.is_file():
            check_paper(source)
            papers += 1
    counts = [check_markdown(path) for path in files]
    print(f"Checked {sum(n for n, _ in counts)} local links in {len(files)} Markdown files.")
    print(f"Matched {sum(n for _, n in counts)} Lean declaration names at their linked lines.")
    print(f"Checked labels and citations in {papers} single-file LaTeX manuscripts.")


if __name__ == "__main__":
    main()
