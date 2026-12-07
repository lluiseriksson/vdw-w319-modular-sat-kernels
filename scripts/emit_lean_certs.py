import json
import pathlib

root = pathlib.Path(__file__).resolve().parent.parent
d = json.loads((root / "scripts" / "lean_rup_data.json").read_text(encoding="utf-8"))

lines = [
    "import VdW319Kernels",
    "",
    "set_option maxRecDepth 32768",
    "",
    "namespace VdW319Certs",
    "open VdW319Kernels",
    "",
]

def fmt_cl(cl):
    return "[" + ", ".join(f"({v}, {str(p).lower()})" for v, p in cl) + "]"

for name, info in d["rups"].items():
    k, n = info["k"], info["n"]
    steps_str = ",\n  ".join(
        "(" + fmt_cl(cl) + ", [" + ", ".join(str(x) for x in h) + "])"
        for cl, h in info["steps"]
    )
    lines.append(f"def rupProof_{name}_{n} : List (Clause × List Nat) := [\n  {steps_str}\n]")
    lines.append(f"theorem vdw_3_{k}_upper_{n}_verified : ∀ σ : Nat → Bool, evalCNF σ (vdwCNF {k} {n}) = false := by")
    lines.append("  intro σ")
    lines.append(f"  cases hc : evalCNF σ (vdwCNF {k} {n}) with")
    lines.append("  | false => rfl")
    lines.append(f"  | true => exact False.elim (checkRupProof_unsat_sound rupProof_{name}_{n} (vdwCNF {k} {n}) σ hc rfl)")
    lines.append("")

for k_str, bits in d["witnesses"].items():
    k = int(k_str)
    n_lo = len(bits)
    bstr = ", ".join(str(b).lower() for b in bits)
    lines.append(f"def witness_W3_{k}_{n_lo} : List Bool := [{bstr}]")
    lines.append(f"theorem vdw_3_{k}_lower_{n_lo}_verified : checkVdWLower {k} {n_lo} witness_W3_{k}_{n_lo} = true := rfl")
    lines.append("")

lines.append("end VdW319Certs")
out_path = root / "lean" / "VdW319Certs.lean"
out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
print(f"Wrote {out_path} cleanly, lines={len(lines)}")
