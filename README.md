# Landau–Maxwell entropy production in Lean 4

[Read the two-page research brief (English PDF)](Brief/Report-en.pdf) · [View the Lean theorems](Brief/Results.lean)

This repository records an AI-assisted formalization for the spatially homogeneous Landau equation with Maxwellian molecules. The comparison for the closed entropy production has multiplier `exp (-2*m*(t-s))` for mass `m > 0` and `0 ≤ s ≤ t`. The kernel is normalized by `1/(d-1)`. This is a source snapshot for independent verification. It makes no priority claim.

## Proof entry points

- [Weak solutions and the closed functional](Lean/Landau/PaperStatement.lean)
- [No waiting time, optimal multiplier, and well-posedness](Lean/Landau/Paper.lean)
- [Comparison with the normalized question](SemanticAudit/Verified.lean)
- [Improved denominator](NewBounds/Main.lean) and [finite nonradial witness](NewBounds/EscapeResult.lean)
- [Three summary theorems and eight axiom queries](Brief/Results.lean)
- [Explicit limit, finite witness, and comparison of theorem types](Review/Checks.lean)

The argument uses the derivative formula, coordinate-plane estimates and regularization of [Jiang, Qiu, Hao and Liu, §§3–4](https://arxiv.org/abs/2611.40863). Their §8 asks about removing the waiting time in [Tabary, Theorem 1.3](https://arxiv.org/abs/2601.03107). The source uses strengthened static estimates.

## Snapshot integrity

[SHA256SUMS](SHA256SUMS) covers 451 Lean files, two Lean audit templates and three build inputs. The lockfile pins nine dependencies, including Mathlib at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Documentation and Git settings are outside the manifest. Each entry has the SHA-256 of the exact file bytes, two spaces, its repository-relative path and LF. Entries are sorted by path using ASCII order.

| Digest | SHA-256 |
|---|---|
| SHA256SUMS itself | `5efa8c6a868e2029255b853d20392916e1e057369a806bf69fa735d33bbff9fa` |
| Lines of SHA256SUMS ending in `.lean`, including LF | `cf76d93191ff26e33e8f6e0e48ffd86fb1f210cae1347f27d45ba50211914515` |

From the repository root on a system with GNU coreutils, Lean 4.37.0 via elan, and Python 3.10 or newer, run the following commands. The first three verify the snapshot. Lake downloads the pinned dependencies if needed.

```sh
sha256sum -c SHA256SUMS
sha256sum SHA256SUMS
grep '\.lean$' SHA256SUMS | sha256sum
cd Lean
lake exe cache get
lake --wfail build Landau
```

## Extension checks

From the same `Lean` directory, this optional Bash block builds the extension modules in dependency order and checks the two small entry points. It then runs the semantic audit and replays the base library, all 110 extension modules and their dependencies in a fresh kernel environment. It uses a temporary directory and keeps all project sources unchanged. The two optional exporter programs that import `LeanExport.Basic` are outside the proof dependency graph.

```bash
lake env python3 - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import os, re, subprocess

root = Path.cwd().parent
files = {}
for group in ("SemanticAudit", "NewBounds", "Brief", "Review"):
    for path in (root / group).rglob("*.lean"):
        if path.name in {"ExportAll.lean", "Audit.lean"}:
            continue
        files[".".join(path.relative_to(root).with_suffix("").parts)] = path
assert len(files) == 110
deps = {name: set(re.findall(r"^(?:public )?import ([\w.]+)", p.read_text(encoding="utf-8"), re.M)) & files.keys()
        for name, p in files.items()}

with TemporaryDirectory() as tmp:
    out = Path(tmp).resolve()
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ["LEAN_PATH"])
    done = set()
    while len(done) < len(files):
        ready = sorted(n for n in files if n not in done and deps[n] <= done)
        if not ready:
            raise RuntimeError("cyclic imports")
        for name in ready:
            obj = out / (name.replace(".", "/") + ".olean")
            obj.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(["lean", "--error=warning", "--root=" + str(root),
                            "-o", str(obj), str(files[name])], env=env, check=True)
            done.add(name)
    # The audit reads source paths relative to the repository root.
    subprocess.run(["lean", "--error=warning", str(root / "SemanticAudit/Audit.lean")],
                   env=env, cwd=root, check=True)
    # leanchecker --fresh accepts a single module, so import everything into one.
    replay = out / "Replay.lean"
    replay.write_text("".join(f"import {name}\n" for name in ["Landau", *sorted(files)]),
                      encoding="utf-8")
    subprocess.run(["lean", "--root=" + str(out), "-o", str(out / "Replay.olean"), str(replay)],
                   env=env, check=True)
    subprocess.run(["leanchecker", "--fresh", "-v", "Replay"], env=env, check=True)
PY
```

The original checks used the pinned Lean toolchain on Windows. The base library, semantic audit, NewBounds aggregate and Brief.Results were replayed together using `leanchecker --fresh`. The separate Review.Checks file was subsequently compiled with warnings treated as errors. The source snapshot does not include build caches or third-party sources.
