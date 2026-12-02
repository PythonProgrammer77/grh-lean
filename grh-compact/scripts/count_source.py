"""Count physical lines, lines containing Lean code, and unmodified source bytes."""

from pathlib import Path
import re
import sys


def count(path):
    raw = path.read_bytes()
    lines = raw.decode().split("\n")
    if not lines[-1]:
        lines.pop()

    depth = 0
    quoted = False
    code_lines = 0
    for line in lines:
        i = 0
        has_code = False
        while i < len(line):
            if depth:
                marker = re.search(r"/-|-/", line[i:])
                if not marker:
                    break
                depth += 1 if marker[0] == "/-" else -1
                i += marker.end()
            elif quoted:
                has_code = True
                if line[i] == "\\":
                    i += 2
                else:
                    quoted = line[i] != '"'
                    i += 1
            elif line.startswith("--", i):
                break
            elif line.startswith("/-", i):
                depth = 1
                i += 2
            else:
                quoted = line[i] == '"'
                has_code |= not line[i].isspace()
                i += 1
        code_lines += has_code
    if depth or quoted:
        raise ValueError(f"Unclosed comment or string in {path}")
    return len(lines), code_lines, len(raw)


if __name__ == "__main__":
    files = set()
    for arg in map(Path, sys.argv[1:] or ["src"]):
        files.update(arg.rglob("*.lean") if arg.is_dir() else [arg])
    totals = tuple(map(sum, zip(*(count(p) for p in files))))
    print("files physical code bytes")
    print(len(files), *totals)
