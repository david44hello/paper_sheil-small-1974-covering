# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 22 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 2.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Sheil.Paper.abs_domain` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.abs_self_inversive` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.abs_zeros_conj_inv` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.abs_zeros_inv` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.cor_3_5` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.ex_5_1` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.ex_5_2` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_2_1_a` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_2_1_b` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_2_1_mirror` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_2_2_a` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_2_2_b` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_2_2_c` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.lem_3_2` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.prop_3_3` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.rem_4_2_dist` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.rem_4_2_equiv` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.rem_4_2_middle_used_only` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.rem_4_2_no_coef` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.rem_4_2_off_middle` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.thm_3_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Sheil.Paper.thm_4_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
