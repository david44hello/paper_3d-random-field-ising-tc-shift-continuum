# Kernel axiom audit

Lean reported dependencies for 42 distinct declarations in 42 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `RandomFieldIsing.abs_mean_spin_le` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.coefficient_tendsto_zero` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.disorder_mean_one` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eps_fourth_negligible` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_14_choice` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_14_first_term` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_19_log_odds_change` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_22_cauchy_schwarz` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_27_scale_ratio` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_2_sum_squares` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_33_correlation_length` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_39_orthogonality` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_3_pins` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.eq_44_log_taylor` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.field_derivative` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.first_exit` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_2_3_variance_lower` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_3_2` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_3_2_ghost_table` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_3_2_monotone_odds` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_3_2_table_bridge` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_1_second_moment` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_1_tail` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_1_uniform` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_2_disc_bound` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.lemma_5_3_subgaussian` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.nonconstant_two_intervals` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.osc_indep_fields_on_B` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.osc_is_range` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.osc_mono` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.pinned_mean_sub_mean` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.restore_step` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.tanh_moments` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.tanh_representation` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_4_cutoff_limit` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_4_smear_second_moment` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_5_single_site` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_6_amplitude_integral` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_6_pressure_limit` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_6_single_site_ratio` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.thm_5_6_symmetrize` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `RandomFieldIsing.two_interval_lower_bound` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
