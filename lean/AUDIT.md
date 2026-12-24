# Kernel axiom audit

Lean reported dependencies for 22 distinct declarations in 23 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 5.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RandomFieldIsing.correlation_lengths` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.crossover_scale_exponent` | 7, 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.dingSongSunComparison` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.disconnected_decay` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.exists_block_variances` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.exists_boundary_decay` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.exists_covar_decay` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.exists_siteMean_tail` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.exists_weak_oscillation` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.field_second_moment` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_1_tail_proof` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_1_uniform_proof` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.oddsBound_of_shellLog` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.proposition_4_1` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.random_field_lowers_critical_temperature` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.tendsto_blockScale_ratio` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.theorem_1_1` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.theorem_1_2` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.theorem_1_3` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.theorem_1_4` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.theorem_1_5` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.zero_field_coexistence` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
