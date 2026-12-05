# Stronger lower bounds for q(5), checked in Lean

**Website:** https://gamer6969795.github.io/Busy-Beaver/

This repository strengthens the Lean-checked, I3-free bound for $q(5)$ in
[hzyhhzy/laver-table-results](https://github.com/hzyhhzy/laver-table-results/tree/788199b7fa10a0eb4187da18b473613eb6fa42fe/q5).
Here $q(5)$ is the first order at which the first row of the binary Laver table reaches period 32.
Write $\Lambda=\lim(\mathrm{BMS})$. The FGH and BM4 conventions are those of the original project.

| Version | Bound (if $q(5)$ exists) | Lean theorem |
|---|---|---|
| Original | $q(5)>F_{\Lambda+\omega+1}(3)$ | `q5_original_bms_bound` |
| Step 1 | $q(5)>F_{\Lambda+\omega+1}\bigl(F_{\Lambda+\omega}(3)\bigr)$ | `q5_nested_original_bms_bound` |
| **Step 2** | $q(5)>F_{\Lambda+\omega+1}(N),\ N=F_{\Lambda+F_\Lambda(F_\Lambda(3))+1}(3)$ | `q5_strong_original_bms_bound` |

The strongest form, `threshold_strong_original_bms_bound`, gives

$$q(5)>2^{F_\Lambda(Y)+1},\qquad Y=F_{\Lambda+\omega}^{\,F_\Lambda(N)+1}(N),$$

which is at least $F_{\Lambda+\omega+1}(N)$.

Every value is an actual finite evaluation for the original numerical BM4 rule, not a value of a totalized function. The new theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide`, no new axiom and no I3 hypothesis. Lean also proves that each step dominates the one before it (`original_value_lt_nested_value`, `previous_inner_le_strong_inner`).

## How

The finite Laver-table construction is **unchanged**. Both strengthenings use the same budget, `finite_feedback_stops`, and only reuse slack in the numerical layer.

1. The final upgrade runs the dynamic stage $D(\mathrm{dynamic}(18))+1\ge 2^{F_\Lambda(N)+1}$ times. The original proof used 4 of these runs. The new proofs use $N+2$ or $F_\Lambda(N)+2$ of them.
2. The first dynamic step runs `stage` at depth $\log_2 D(\mathrm{base}(18))\ge F_\Lambda(F_\Lambda(3))+1$. The original proof used depth 4.

Both ideas stay at ordinal level $\Lambda+\omega+1$, below $F_{\Lambda+\omega+2}(3)$. A higher level would need another upgrade on the finite-table side.

## Files

- [`lean/ImprovedBound.lean`](lean/ImprovedBound.lean): step 1
- [`lean/StrongerBound.lean`](lean/StrongerBound.lean): step 2
- [`build.sh`](build.sh): fetches upstream at commit `788199b`, adds both modules and runs `lake build` on all 156 modules. It then checks the axiom reports.

The upstream project has no license, so this repository does not re-host it. It contains only the new files.

## Verify

Install [elan](https://github.com/leanprover/elan), then run:

```sh
./build.sh
```

The script uses Lean 4.33.1 through upstream's `lean-toolchain` and takes about 2 minutes. CI runs the same script.

## Credit

The Laver-table construction, the BMS/FGH machinery and the original theorem are by the authors of
[hzyhhzy/laver-table-results](https://github.com/hzyhhzy/laver-table-results). The numerical BM4 modules come from
[EgoFakeFantasy/BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean).
The two modules here only add the strengthenings.
