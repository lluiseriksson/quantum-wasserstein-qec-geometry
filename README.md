# Exact Quantum Wasserstein-1 Geometry

[![CI Verification](https://github.com/lluiseriksson/quantum-wasserstein-qec-geometry/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/quantum-wasserstein-qec-geometry/actions/workflows/ci.yml)

**Paper:** *Exact Quantum Wasserstein-1 Geometry: Error-Correcting Code Distance Laws, Stabilizer Krylov Equalities, Schmidt-Entanglement Formulas, and Entanglement-Assisted Channel Contraction*  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)

## Five Exact Main Results

1. **Universal Quantum Error-Correcting Code $W_1$-Distance Law (Theorem 2.2 & Corollary 2.3):** For every quantum code $\mathcal{C} \subseteq (\mathbb{C}^d)^{\otimes n}$ of Knill–Laflamme distance $\delta \ge 1$ (stabilizer or non-stabilizer, degenerate or non-degenerate, odd or even $\delta$, arbitrary $d \ge 2$) and every pair of code states $\rho, \sigma$ supported on $\mathcal{C}$,
   $$\|\rho - \sigma\|_{W_1} \;\ge\; \delta \cdot \frac{1}{2}\|\rho - \sigma\|_1,$$
   with exact saturation on $[[4,2,2]]$ ($\delta = 2$) and $[[5,1,3]]$ ($\delta = 3$), and noisy-memory separation $W_1(\mathcal{N}(\rho), \mathcal{N}(\sigma)) \ge \delta\cdot\frac{1}{2}\|\rho-\sigma\|_1 - 2\sum_{i=1}^n \varepsilon_i$.
2. **Universal Krylov Filtration, Exact Stabilizer Identity, Global $\mathrm{AME}(4,3)$ Minimizer & Exact $|W_3\rangle$ Gap (Theorem 3.1):**
   - Exact equality $W_1(|\psi_0\rangle, I/d^n) = \frac{1}{d^n}\sum_{s \in \mathbb{F}_d^n} d_{\mathrm{syn}}(s)$ and $W_1(|\psi_0\rangle, |\psi_s\rangle) = d_{\mathrm{syn}}(s)$ for every prime-$d$ stabilizer state.
   - Exact global minimizer $\min_{|\psi\rangle \in (\mathbb{C}^3)^{\otimes 4}} W_1(|\psi\rangle, I/81) = \frac{128}{81}$, attained by $\mathrm{AME}(4,3) = [[4,0,3]]_3$.
   - Exact irrational non-stabilizer separation $W_1(|W_3\rangle, I_8/8) = \frac{11 + \sqrt{33}}{16} > 1 = \mathrm{Krylov}(|W_3\rangle)$ via explicit primal–dual matrices in $\mathbb{Q}(\sqrt{33})$.
3. **Exact All-$n$, All-$d$ $\mathrm{GHZ}_{n,d}$ Coherence Surplus (Theorem 4.1):** For every $n \ge 2$ and $d \ge 2$,
   $$W_1\!\left(|\mathrm{GHZ}_{n,d}\rangle, \frac{I}{d^n}\right) \;=\; W_1\!\left(\rho_{\mathrm{cl}, n, d}, \frac{I}{d^n}\right) + \frac{d - 1}{d^n} \;\stackrel{d=2}{=}\; \frac{n}{2} - \frac{n}{2^n}\binom{n-1}{\lfloor n/2\rfloor} + \frac{1}{2^n}.$$
4. **Exact All-$d$ Schmidt-to-Product Geometry & Fidelity–Wasserstein Inversion (Theorem 5.1 & Corollary 5.2):**
   $$W_1(|\psi\rangle, |00\rangle) = (1 - p_0) + \sqrt{1 - p_0}, \qquad W_1(|\psi\rangle, |01\rangle) = 2 - \frac{3}{2}(p_0 + p_1) + \sqrt{\frac{1}{4}(p_0 + p_1)^2 + p_0 p_1},$$
   proving that for every $d \ge 3$, $W_1(|\Phi_d^+\rangle, |01\rangle) < W_1(|\Phi_d^+\rangle, |00\rangle)$ even though $|01\rangle \perp |\Phi_d^+\rangle$ while $|00\rangle$ maximizes fidelity.
5. **Complete-Contraction Tensorization & Unbounded Werner–Holevo Amplification (Theorem 6.1 & Corollary 6.3):** $\eta_{W_1}(\bigotimes_i \Phi_i) \le \max_i \eta_{\mathrm{cb}}^{\mathrm{tr}}(\Phi_i)$, while $\eta_{W_1}(\mathcal{W}_d) = \frac{1}{d-1}$ vs. $\eta_{W_1}^{\mathrm{EA}}(\mathcal{W}_d) \ge \frac{\cot(\pi/(2d))}{d-1} \to \frac{2}{\pi}$, giving an unbounded $\cot(\frac{\pi}{2d}) \sim \frac{2}{\pi} d$ amplification and the sharp restricted partial-transpose bound $\|Y^{\Gamma_1}\|_1 \le (d - 1)\|Y\|_1$ on $\ker(\operatorname{tr}_1)$.

## Repository Layout

- `lean/QuantumWassersteinQEC.lean` — 24 standalone zero-Mathlib Lean 4.36.0 kernel certificates (`-DwarningAsError=true`, `0 sorry`).
- `lean/AuditAxioms.lean` — 24/24 axiom audit (core axioms only).
- `scripts/verify_quantum_wasserstein_qec.py` — AST-audited zero-float SymPy verification (`ZERO_FLOAT_AST_CLEAN`).
- `tests/test_quantum_wasserstein_qec.py` — 6-test zero-float pytest suite.
- `manuscript/main.tex` — Complete publication-grade LaTeX manuscript.

## Quick Verification

```bash
cd lean && lake build QuantumWassersteinQEC && lake env lean AuditAxioms.lean
cd .. && python scripts/verify_quantum_wasserstein_qec.py && pytest -v
```

## License

- Manuscript (`manuscript/`): **CC-BY-4.0**
- Code & Lean 4 formalization (`lean/`, `scripts/`, `tests/`): **MIT**
