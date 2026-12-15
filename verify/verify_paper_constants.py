"""
Automated constant synchronization and style audit between:
  - paper/main.tex
  - verify/certified_constants.json
  - verify/verify_zero_float.py
  - lean/BusemannPettySurfaceArea.lean
Author: Lluis Eriksson
"""

import json
import os
import re

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    tex_path = os.path.join(REPO_ROOT, "paper", "main.tex")
    json_path = os.path.join(REPO_ROOT, "verify", "certified_constants.json")
    lean_path = os.path.join(REPO_ROOT, "lean", "BusemannPettySurfaceArea.lean")

    with open(tex_path, "r", encoding="utf-8") as f:
        tex = f.read()
    with open(json_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    with open(lean_path, "r", encoding="utf-8") as f:
        lean = f.read()

    # 1. Author gate: exact "Lluis Eriksson", zero accented i
    assert r"\author{Lluis Eriksson}" in tex, "Missing canonical unaccented author Lluis Eriksson"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, "Accented author found!"

    # 2. Zero forbidden dashes (--, ---, en-dash, em-dash) in public prose
    assert "--" not in tex, "Found '--' in paper/main.tex"
    assert "\u2013" not in tex, "Found en-dash in paper/main.tex"
    assert "\u2014" not in tex, "Found em-dash in paper/main.tex"

    # 3. Verify all n = 3 exact rational coefficients appear verbatim
    for coeff in ("-70602", "-89150", "-14896", "2082", "-3112", "10^7"):
        assert coeff in tex, f"Missing n=3 coefficient {coeff} in main.tex"

    # 4. Verify all Region I / Lemma B exact rational and integer constants appear verbatim
    must_fracs = [
        ("48", "25"), ("9", "5"), ("81", "25"), ("91", "50"),
        ("4459", "2475"), ("25", "91"), ("97", "200"), ("19", "40"),
        ("2107", "4752"),
        ("2234593", "135135000"), ("100869479", "90090000000"),
        ("14105709209", "10810800000000"), ("130503497745377", "544864320000000000"),
        ("130321", "2012774400"),
    ]
    for num, den in must_fracs:
        assert (f"{num}/{den}" in tex) or (rf"\frac{{{num}}}{{{den}}}" in tex), (
            f"Missing exact fraction {num}/{den} in paper/main.tex"
        )

    must_ints = [
        "378378",
        "62568604000000000000", "13726318702320000000", "-51826632547339440000",
        "30824404153467065892", "-26997603938309812500",
        "66000183675580000000", "60793991259936760000",
        "54656127791437046473", "28295090370137813392",
    ]
    for tok in must_ints:
        assert tok in tex, f"Missing exact integer {tok} in paper/main.tex"

    # 5. Cross-check P0..P4 and B0..B4 between Lean and main.tex
    lean_ints = re.findall(r"def [PB][0-4] : Int :=\s*(-?\d+)", lean)
    assert len(lean_ints) == 10, f"Expected 10 P/B constants in Lean, found {len(lean_ints)}"
    for val in lean_ints:
        assert val in tex, f"Lean constant {val} missing from paper/main.tex"

    # 6. Cross-check certified subinterval counts against JSON
    assert str(cert["n3"]["subintervals_certified"]) in tex, "n=3 subinterval count mismatch"
    assert str(cert["n4_n5"]["4"]["subintervals_certified"]) in tex, "n=4 subinterval count mismatch"
    assert str(cert["n4_n5"]["5"]["subintervals_certified"]) in tex, "n=5 subinterval count mismatch"
    for n_str in ("3", "4", "5"):
        assert str(cert["sharpness_n345"][n_str]["subintervals_certified"]) in tex, (
            f"Sharpness n={n_str} subinterval count mismatch"
        )

    # 7. Cross-check ALL 94 dimensions in Appendix Table 4 against JSON
    def parse_arb_mid(s):
        m = re.match(r"\[?([+-]?[0-9.eE+-]+)", s)
        assert m, f"Cannot parse arb string: {s}"
        return float(m.group(1))

    all_dims = cert["n6_to_99"]["all_dims"]
    assert len(all_dims) == 94
    for n_str, sample in all_dims.items():
        lb_cert = parse_arb_mid(sample["violation_ratio_lower"])
        subs = sample["subs"]
        max_M = sample["max_M"]
        pat = rf"(?:^|&\s*){n_str}\s*&\s*{subs}\s*&\s*{max_M}\s*&\s*(\$>1\$|1\.\d{{6}})"
        m = re.search(pat, tex, flags=re.MULTILINE)
        assert m is not None, f"Missing/mismatched Table 4 entry for n={n_str} (subs={subs}, M={max_M})"
        tok = m.group(1)
        if tok == "$>1$":
            assert lb_cert > 1.0, f"n={n_str} not > 1"
        else:
            lb_tex = float(tok)
            assert lb_tex <= lb_cert, f"Table 4 n={n_str}: tex {lb_tex} > certified {lb_cert}"

    print("PAPER_CONSTANTS_SYNC_PASS: all 94 dimensions, rational, Lean, and certified bounds match!")


if __name__ == "__main__":
    main()
