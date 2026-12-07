# Verified PlonKup Integrating Plookup Into PLONK in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-plonkup/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-plonkup/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *PlonKup: Reconciling Plonk with Plookup* by Luke Pearson, Joshua Fitzgerald, Héctor Masip-Ardevol, Marta Bellés-Muñoz, and Jose Luis Muñoz-Tapia ([IACR ePrint 2022/086](https://eprint.iacr.org/2022/086)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **PlonKup** (24 machine-checked declarations across 4 modules, kernel trust level 0):

- **Selector-Gated 3-Column Lookup (`LookupGateCompression.lean`)**: Formalizes `f_i = q_K(i) · (a_i + ζ b_i + ζ^2 c_i) + (1 - q_K(i)) · dummy_t`, proving why disabled arithmetic rows (`q_K = 0`) MUST map to a valid dummy table entry `t_0 ∈ T` rather than `0` (when `0 ∉ T`)!
- **Adjacent-Difference Lookup Identity (`SortedDifferenceBivariate.lean`)**: Proves for duplicate-stuttered sorted multisets `s` matching `t` that `(γ(1 + β) + s_i + β s_{i+1})` telescopes identically when `s_{i+1} = s_i` (reducing to `(1 + β)(γ + s_i)`) and matches `(γ(1 + β) + t_j + β t_{j+1})` on step transitions!
- **Merged Grand-Product Accumulator (`UnifiedGrandProduct.lean`)**: Formalizes combining copy-constraints and lookup products with independent separation challenge `δ`.
- **Soundness Extractors (`PlonKupSoundnessExtractor.lean`)**: Exhibits an honest-prover completeness failure / soundness bug when `q_K = 0` emits `0 ∉ T` without dummy clamping, and proves 3-challenge `ζ`-tuple extraction!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Compressing `(a_i, b_i, c_i)` 3-wire table queries into `f_i = a_i + ζ · b_i + ζ^2 · c_i` gated by `q_lookup` | `eq_zero_of_isUnit_mul`, `active_lookup_row_selects_triple`, `inactive_arithmetic_row_clamps_to_dummy`, `inactive_row_query_in_table`, `naive_unclamped_zero_outside_table_obstruction`, `three_zeta_separates_triple` | [`LookupGateCompression.lean`](VerifiedPlonKup/LookupGateCompression.lean) |
| Plookup's `(1 + β)`-weighted adjacent-difference polynomial `(1 + β)(γ + f_i) · γ_t(t_i, t_{i+1})` | `plookupFactor_affine`, `stutter_repeat_reduces_to_query_factor`, `three_element_one_query_product_match`, `four_element_two_queries_product_match`, `challenge_gap_scales_next`, `current_eq_of_next_eq`, `distinct_step_captures_ordered_pair`, `stutter_cancels_in_sorted_prefix` | [`SortedDifferenceBivariate.lean`](VerifiedPlonKup/SortedDifferenceBivariate.lean) |
| PlonKup's signature optimization: merging PLONK's copy-permutation accumulator `Z_perm` and Plookup's `Z_lookup`! | `cancel_left_of_right_inv`, `unseparated_product_merge_cancellation_attack`, `delta_linear_batch_prevents_cancellation`, `cyclic_three_row_accumulator_telescope`, `merged_accumulator_saves_one_commitment` | [`UnifiedGrandProduct.lean`](VerifiedPlonKup/UnifiedGrandProduct.lean) |
| Disabled-row (`q_lookup = 0`) table-violation counterexample without dummy-entry clamping, plus `ζ`-extractors | `eq_zero_of_isUnit_mul`, `gamma_pole_annihilates_lookup_product_counterexample`, `plonkup_two_gamma_blocks_pole`, `plonkup_three_challenge_gate_extract`, `plonkup_nonunit_ring_obstruction` | [`PlonKupSoundnessExtractor.lean`](VerifiedPlonKup/PlonKupSoundnessExtractor.lean) |

Total machine-checked declarations audited: **24** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Completeness Failure When `0 ∉ T` Under Naive `q_K · (a + ζ b + ζ^2 c)` Gating ([`LookupGateCompression.lean`](VerifiedPlonKup/LookupGateCompression.lean), [`PlonKupSoundnessExtractor.lean`](VerifiedPlonKup/PlonKupSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: When integrating Plookup into PLONK, non-lookup rows (`q_K = 0`) still participate in the `N`-row grand product over `H`. If a circuit sets `f_i := q_K · query_i`, non-lookup rows emit `f_i = 0`; for any lookup table `T` not containing `(0, 0, 0)` (such as S-boxes or non-zero range tables), honest proofs become **impossible** (`0 ∉ T`)!
   - **Our Solution**: We formalize both this `0 ∉ T` naive-gating obstruction and prove universal completeness + soundness of dummy-clamped gating `f_i := q_K · query_i + (1 - q_K) · t_dummy` (`t_dummy ∈ T`).
2. **Cross-Cancellation Between Copy-Permutation and Lookup Products Without Independent Challenge `δ` ([`UnifiedGrandProduct.lean`](VerifiedPlonKup/UnifiedGrandProduct.lean))**:
   - **Open Problem During Verification**: Multiplying `Π_perm · Π_lookup = 1` directly allows `Π_perm = c ≠ 1` and `Π_lookup = c^{-1} ≠ 1` to cancel!
   - **Our Solution**: We prove both the `c · c^{-1} = 1` unseparated cancellation witness and two-challenge separation soundness.

## Scope

This repository mechanizes dummy-clamped 3-column lookup compression, `(1 + β)` stutter-step adjacent-difference algebra, merged PLONK+Plookup grand products, and `0 ∉ T` / `c · c^{-1}` guards of PlonKup.

## Axiom Audit

[`VerifiedPlonKup/Audit/Axioms.lean`](VerifiedPlonKup/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedPlonKup/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_plonkup,
  author       = {Xu, Hao},
  title        = {{Verified PlonKup}: A {Lean~4} Formalization of Merged Permutation-Lookup Grand Products, Multi-Column Table Compression, and {UltraPLONK} Gate Selectors},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-plonkup}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *PlonKup: Reconciling Plonk with Plookup* by Luke Pearson, Joshua Fitzgerald, Héctor Masip-Ardevol, Marta Bellés-Muñoz, and Jose Luis Muñoz-Tapia ([IACR ePrint 2022/086](https://eprint.iacr.org/2022/086)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
