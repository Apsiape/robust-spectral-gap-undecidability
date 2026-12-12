#!/usr/bin/env python3
"""Print SHA-256 hashes of the project sources and its build/audit configuration."""

import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOP_LEVEL = ("Challenge.lean", "comparator.json", "lakefile.lean", "lake-manifest.json", "lean-toolchain")
SUFFIXES = {".lean", ".py", ".sh", ".txt"}
sources = [ROOT / name for name in TOP_LEVEL]
for directory in ("Additions", "LocalField", "RobustGap", "scripts"):
    sources.extend(path for path in (ROOT / directory).rglob("*") if path.is_file()
                   and path.suffix in SUFFIXES and not path.name.startswith("."))
for file in sorted(sources, key=lambda p: p.relative_to(ROOT).as_posix()):
    digest = hashlib.sha256(file.read_bytes()).hexdigest()
    print(f"{digest}  {file.relative_to(ROOT).as_posix()}")
