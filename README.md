# Complete Negative Resolution of the Busemann-Petty Problem for Surface Area in All Dimensions $n \ge 3$

**Author:** Lluis Eriksson  
**License:** MIT

This repository contains the manuscript and full five-layer formal and computational verification suite resolving the Busemann-Petty problem for surface area negatively in every dimension $n \ge 3$:

> Suppose $K_1, K_2 \subset \mathbb{R}^n$ ($n \ge 3$) are origin-symmetric convex bodies such that
> $\mathrm{Vol}_{n-2}((\partial K_1) \cap u^\perp) \le \mathrm{Vol}_{n-2}((\partial K_2) \cap u^\perp)$
> for all $u \in S^{n-1}$. Does it follow that $\mathrm{Vol}_{n-1}(\partial K_1) \le \mathrm{Vol}_{n-1}(\partial K_2)$?

Konig and Koldobsky (Adv. Math. 346, 2019) proved a negative answer for all $n \ge 14$, leaving $3 \le n \le 13$ open (see also R. J. Gardner, *Geometric Tomography*, Update Version 3.0). We prove the answer is **negative in every dimension $n \ge 3$**, using real-analytic strictly convex origin-symmetric bodies of revolution, together with the sharp cylinder-versus-ball threshold at $n = 6$ (negative for all $n \ge 6$, impossible in both orientations for $n \in \{3, 4, 5\}$). The asymptotic range $n \ge 100$ is proved purely analytically; the low-dimensional range $3 \le n \le 99$ and compact sharpness interval $h \in [2/5, 3]$ are certified via pure-real, zero-float, zero-complex interval arithmetic in `flint.arb`.

## Repository Structure

- `paper/main.tex` and `paper/main.pdf`: Full self-contained manuscript with Appendix A (pure-real quadrature lemmas and complete 94-dimension certificate table).
- `verify/verify_zero_float.py`: Zero-float, zero-complex AST `(0, 0, 0)` exact rational (`fractions.Fraction`) and pure-real FLINT-Arb (`flint.arb` only, zero `flint.acb`, zero `acb.integral`) certification covering:
  - Theorem 4 ($n = 3$ explicit real-analytic strictly convex pair over all $s = \sin^2\theta \in [0, 1]$),
  - Theorem 3 ($n = 4, 5$ cylinder versus oblate ellipsoid over all $\theta \in [0, \pi/2]$),
  - Theorem 2 finite range ($6 \le n \le 99$ cylinder versus ball via monotone left Riemann sums),
  - Theorem 2 uniform analytic tail (all $n \ge 100$ with $c_0 = 48/25$, $\alpha = 9/5$, $N_0 = 100$),
  - Theorem 2 sharpness (both orientations ruled out for all $h > 0$ in $n \in \{3, 4, 5\}$).
- `verify/hp_check.py`: Independent 55-digit `mpmath` numerical cross-check (`HP_ALL_PASS`).
- `verify/verify_paper_constants.py`: Automated constant synchronization audit between `paper/main.tex`, `verify/certified_constants.json`, and `lean/BusemannPettySurfaceArea.lean`.
- `tests/test_verification.py`: `pytest -W error` test suite including adversarial negative controls.
- `lean/BusemannPettySurfaceArea.lean`: Lean 4.36.0 (`Init`-only, zero `sorry`, zero `admit`, zero `native_decide`, axioms restricted to `{propext, Quot.sound}`) formalization of the nine underlying integer and polynomial identities.

## Reproducing All Five Verification Layers

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/verify_paper_constants.py
pytest -W error tests/test_verification.py
lean -DwarningAsError=true lean/BusemannPettySurfaceArea.lean
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/main.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=paper paper/main.tex
```
