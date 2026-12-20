# From the theorems to Lean

The links go to declarations in the proof of [Intervals of binary determinants and inverse entries](binary-determinant-intervals.pdf). The two projects use the same namespaces and should be built separately. Each contains a restatement of the target in terms of standard Mathlib operations.

| Scope | Restatement | Main declaration |
|---|---|---|
| Signed targets, constant $10^{10}$ | [Signed statement](lean/Statement.lean) | [`BD.Combined.interval`](lean/Proof/Combined.lean#L101) |
| Nonnegative targets, constant $8.9$ | [Nonnegative statement](lean-sharper-constant/Statement.lean) | [`BD.Optim.below_nine`](lean-sharper-constant/Constants/Stitch.lean#L116) |

The sharper estimate combines [orders 2 to 509](lean-sharper-constant/Constants/StitchSmall.lean#L492), [orders 510 to 65,535](lean-sharper-constant/Constants/Stitch.lean#L19) and [the estimate for larger orders](lean-sharper-constant/Constants/LiftTable.lean#L174). The last step enlarges the order by identity padding. The remaining links concern the signed project and the other results of the paper.


## Witnesses and order conventions

| Proof step | Lean declarations |
|---|---|
| Binary entries, inverse and row replacement | [`Presentation.DetRange.inverse_witness`](lean/Presentation/Cofactor.lean#L66), [`Presentation.DetRange.replace_value`](lean/Presentation/Cofactor.lean#L75), [`Presentation.DetRange.replace_binary`](lean/Presentation/Cofactor.lean#L86) |
| Finite types to prescribed order | [`BD.realized_iff`](lean/Proof/Endpoints.lean#L62), [`BD.entry_iff_inverse`](lean/Proof/Endpoints.lean#L71) |
| Maximum and consecutive endpoints | [`BD.maximizer`](lean/Proof/Endpoints.lean#L45), [`BD.star_spec`](lean/Proof/Endpoints.lean#L128), [`BD.b_spec`](lean/Proof/Endpoints.lean#L132), [`BD.bStar_le_b`](lean/Proof/Endpoints.lean#L119), [`BD.b_le_M`](lean/Proof/Endpoints.lean#L121) |
| Padding and expansion | [`BD.M_mono`](lean/Proof/Endpoints.lean#L102), [`BD.b_mono`](lean/Proof/Endpoints.lean#L138), [`BD.bStar_mono`](lean/Proof/Endpoints.lean#L136), [`BD.M_succ`](lean/Proof/Endpoints.lean#L141), [`BD.M_expand`](lean/Proof/Gap.lean#L21) |

## Transfer from a maximum

### Transfer and comparison with Hadamard orders

| Proof step | Lean declarations |
|---|---|
| Theorem A, §§2–7 | [`BD.Flip.interval_theorem`](lean/Proof/FlipTransfer.lean#L104), [`BD.interval_theorem`](lean/Proof/Interval.lean#L97), [`BD.interval_endpoint`](lean/Proof/Interval.lean#L87), [`BD.interval_integer`](lean/Proof/Interval.lean#L90) |
| Appendix B · distance conditioning | [`BD.Distance.interval_theorem`](lean/Proof/DistanceTransfer.lean#L20) |
| Appendix B · one-bit Fourier route | [`BD.Fair.interval_theorem`](lean/Proof/FairTransfer.lean#L123) |
| §7.3 · Combined bound | [`BD.maximum_square`](lean/Proof/Combined.lean#L16), [`BD.finish_transfer_tight`](lean/Proof/FiniteTransfer.lean#L46), [`BD.Combined.fallback`](lean/Proof/Combined.lean#L36), [`BD.Combined.reserve`](lean/Proof/Combined.lean#L58), [`BD.Combined.endpoint`](lean/Proof/Combined.lean#L95), [`BD.Combined.interval`](lean/Proof/Combined.lean#L101), [`BD.Combined.gaps`](lean/Proof/Combined.lean#L118), [`BD.Combined.distance`](lean/Proof/Combined.lean#L126) |
| §7 · Signed extension and large orders | [`BD.signed_interval`](lean/Proof/Signed.lean#L33), [`BD.interval_large`](lean/Proof/Interval.lean#L57) |
| Theorem A, §7 | [`BD.same_order_product`](lean/Proof/Gap.lean#L46), [`BD.log_gaps`](lean/Proof/Gap.lean#L89), [`BD.gap_asymptotic`](lean/Proof/Gap.lean#L95) |
| Theorem C, §§11–13 | [`BD.distance_bound`](lean/Proof/Distance.lean#L53), [`BD.hadamard_gap`](lean/Proof/Distance.lean#L62), [`BD.corollary_two`](lean/Proof/Subpower.lean#L84), [`BD.subpower_comparison`](lean/Proof/Subpower.lean#L102) |

### Primitive frames and binary realization

| Proof step | Lean declarations |
|---|---|
| §§2, 6 · Definition of primitivity | [`BD.primitive_iff_gcd`](lean/Proof/Primitivity.lean#L74), [`BD.primitive_iff_completion`](lean/Proof/Primitivity.lean#L76), [`BD.primitive_iff_maximalGcd`](lean/Proof/Rectangular.lean#L72), [`BD.primitive_iff_join`](lean/Proof/Rectangular.lean#L75) |
| Proposition 6.4 · General rectangular case | [`BD.fullMod_iff_minorsGcd`](lean/Proof/GeneralPrimitive.lean#L54), [`BD.fullMod_iff_completion`](lean/Proof/GeneralPrimitive.lean#L207), [`BD.fullMod_square`](lean/Proof/GeneralPrimitive.lean#L218) |
| §2 · dividing by a selected minor | [`Presentation.DetRange.short_determinant`](lean/Presentation/Residues.lean#L91), [`BD.centered_row`](lean/Proof/Rounding.lean#L46), [`BD.rounded_determinant`](lean/Proof/SignedTransfer.lean#L12) |
| §2 · signed binary coding | [`Presentation.DetRange.bank`](lean/Presentation/DigitBank.lean#L62), [`Presentation.DetRange.digits`](lean/Presentation/Border.lean#L136), [`Presentation.DetRange.inflate_drives`](lean/Presentation/Inflate.lean#L59), [`BD.signed_digits`](lean/Proof/SignedBorder.lean#L58) |
| Theorem 2.3 | [`Presentation.DetRange.scaled_primitive_interval`](lean/Presentation/Primitive.lean#L99), [`BD.signed_minor`](lean/Proof/Rectangular.lean#L39), [`BD.rectangular_transfer`](lean/Proof/Rectangular.lean#L85) |
| Theorem 2.3 · Signed refinement | [`BD.signed_transfer`](lean/Proof/SignedTransfer.lean#L42) |

### Simultaneous rank estimates under independent perturbations

| Proof step | Lean declarations |
|---|---|
| §§3–4 · product space | [`BD.Law.resample`](lean/Proof/Law.lean#L89), [`BD.Flip.affine`](lean/Proof/Independent.lean#L125) |
| Lemma 3.1 | [`BD.Flip.seven`](lean/Proof/OneNormal.lean#L60) |
| Lemma 3.2 · cancellation over infinitely many fields | [`BD.detecting_det`](lean/Proof/Pivots.lean#L101), [`BD.candidates_exist`](lean/Proof/Primes.lean#L95), [`BD.support_certificate`](lean/Proof/Support.lean#L84), [`BD.hidden_support`](lean/Proof/ShortSupport.lean#L73), [`BD.hidden_union_small`](lean/Proof/ShortSupport.lean#L28) |
| §4 · Union bound over prime divisors | [`BD.Flip.unseen_bound`](lean/Proof/FlipTests.lean#L82), [`BD.Flip.lemma_four_union`](lean/Proof/FlipRank.lean#L41), [`BD.Flip.lemma_four`](lean/Proof/FlipRank.lean#L52) |
| §4 · Active coordinates | [`BD.active_of_few`](lean/Proof/ShortSupport.lean#L107), [`BD.Flip.lemma_five`](lean/Proof/FlipRank.lean#L61) |
| §4 · Repeated failures | [`BD.failure_list`](lean/Proof/Failures.lean#L75), [`BD.repeated_capture`](lean/Proof/Failures.lean#L141), [`BD.Flip.repeated_bound`](lean/Proof/FlipTests.lean#L112), [`BD.Flip.lemma_six`](lean/Proof/FlipRank.lean#L126) |
| Proposition 4.1 · including the probability lower bound | [`BD.positive_maximizer`](lean/Proof/FlipConclusion.lean#L12), [`BD.Flip.complement_max`](lean/Proof/FlipMean.lean#L93), [`BD.Flip.signed_moment`](lean/Proof/FlipMean.lean#L110), [`BD.Flip.rare`](lean/Proof/FlipRank.lean#L104), [`BD.Flip.success_probability`](lean/Proof/FlipConclusion.lean#L56), [`BD.Flip.nine`](lean/Proof/FlipConclusion.lean#L98) |
| Appendix A · Alternative perturbation | [`BD.avg_refresh`](lean/Proof/Refresh.lean#L79), [`BD.Sampler.retention`](lean/Proof/Sampler.lean#L47), [`BD.exceptional`](lean/Proof/Perturb.lean#L60), [`BD.perturb`](lean/Proof/Perturb.lean#L124) |

### Reducing modular deficiency

| Proof step | Lean declarations |
|---|---|
| Lemma 5.1 · Alternative to §5 | [`BD.box_bound`](lean/Proof/Box.lean#L78), [`BD.select_vector`](lean/Proof/Selection.lean#L69), [`BD.score_step`](lean/Proof/Score.lean#L63), [`BD.single_step`](lean/Proof/Step.lean#L61), [`BD.code_square`](lean/Proof/Coding.lean#L106) |
| Proposition 5.2 · Logarithmic to constant | [`BD.halve`](lean/Proof/Halving.lean#L74), [`BD.reduce_deficiency`](lean/Proof/Reduction.lean#L91), [`BD.constant_deficiency`](lean/Proof/Reduction.lean#L114) |
| B.1 · append $k$ fair columns | [`BD.Fair.columns_bound`](lean/Proof/FairColumns.lean#L115), [`BD.Fair.detect`](lean/Proof/Fresh.lean#L77), [`BD.Fair.probe_le`](lean/Proof/Fresh.lean#L95), [`BD.Fair.transfer_short`](lean/Proof/FairFrame.lean#L20), [`BD.Fair.append_columns`](lean/Proof/FairFrame.lean#L128) |
| B.2 · Acceptance and exact conditional law | [`BD.Distance.shifted_moments`](lean/Proof/Height.lean#L35), [`BD.Distance.distance_probability`](lean/Proof/Height.lean#L78), [`BD.Distance.conditional_law`](lean/Proof/Condition.lean#L69), [`BD.Distance.draw_law`](lean/Proof/Acceptance.lean#L28), [`BD.Distance.conditional_cost`](lean/Proof/Condition.lean#L74) |
| B.2 · Real volume under distance conditioning | [`BD.Distance.schur`](lean/Proof/RowVolume.lean#L20), [`BD.Distance.gram_rank`](lean/Proof/RowVolume.lean#L137), [`BD.Distance.initial_volume`](lean/Proof/Acceptance.lean#L92), [`BD.Distance.run_past`](lean/Proof/Acceptance.lean#L52), [`BD.Distance.run_volume`](lean/Proof/Acceptance.lean#L126), [`BD.Distance.real_volume`](lean/Proof/Acceptance.lean#L148) |
| B.3 · Alternative determinant retention | [`BD.Fair.force_det`](lean/Proof/PivotRow.lean#L18), [`BD.Fair.force_bound`](lean/Proof/PivotRow.lean#L35), [`BD.Fair.history_det`](lean/Proof/PivotRow.lean#L119), [`BD.Fair.history_past`](lean/Proof/PivotRow.lean#L90) |
| B.4 · Fourier bounds | [`BD.Fair.inversion`](lean/Proof/CharSum.lean#L58), [`BD.Fair.ten`](lean/Proof/Fourier.lean#L42), [`BD.Fair.gaussian_tail`](lean/Proof/Gaussian.lean#L25), [`BD.Fair.eleven`](lean/Proof/Fourier.lean#L116), [`BD.Fair.estimates`](lean/Proof/TestNormals.lean#L75), [`BD.Fair.estimates_at`](lean/Proof/PivotTest.lean#L11) |
| B.5–B.6 · All prime fields, distance conditioning | [`BD.Distance.stall_estimates`](lean/Proof/DistanceTest.lean#L12), [`BD.Distance.recorded_drop`](lean/Proof/DistanceRank.lean#L101), [`BD.Distance.announce_past`](lean/Proof/DistanceRank.lean#L95), [`BD.Distance.record_stalls`](lean/Proof/DistanceRank.lean#L126), [`BD.Distance.small_sum`](lean/Proof/DistanceProbability.lean#L36), [`BD.Distance.large_sum`](lean/Proof/DistanceProbability.lean#L114), [`BD.Distance.conditioned_bound`](lean/Proof/DistanceProbability.lean#L123) |
| B.5–B.6 · All prime fields, pivot choice | [`BD.Fair.miss_records`](lean/Proof/PivotRank.lean#L111), [`BD.Fair.recorded_past`](lean/Proof/PivotRank.lean#L105), [`BD.Fair.capture`](lean/Proof/PivotRank.lean#L121), [`BD.Fair.small_bound`](lean/Proof/PivotSmall.lean#L67), [`BD.Fair.big_bound`](lean/Proof/PivotLarge.lean#L83), [`BD.Fair.pivot_bound`](lean/Proof/PivotLarge.lean#L92) |
| B.6 · distance conditioning | [`BD.Distance.conditioned_rows`](lean/Proof/DistanceProbability.lean#L145), [`BD.Distance.twelve`](lean/Proof/DistanceSquare.lean#L34) |
| B.6 · pivot choice | [`BD.Fair.regime`](lean/Proof/FairScale.lean#L65), [`BD.Fair.append_rows`](lean/Proof/PivotLarge.lean#L114), [`BD.Fair.twelve`](lean/Proof/FairSquare.lean#L73) |
| Proposition 6.2 and Corollary 6.3 | [`BD.cover_columns`](lean/Proof/ColumnPairs.lean#L155), [`BD.safe_row`](lean/Proof/Fill.lean#L76), [`BD.fill`](lean/Proof/Fill.lean#L85), [`BD.bounded_frame`](lean/Proof/Frame.lean#L72), [`BD.completion_at`](lean/Proof/Completion.lean#L48), [`BD.lemma_seven`](lean/Proof/Completion.lean#L72) |
| §7, B.6 · Final digit and order budgets | [`BD.finish_transfer`](lean/Proof/FiniteTransfer.lean#L72), [`BD.Flip.transfer`](lean/Proof/FlipTransfer.lean#L63), [`BD.finite_transfer`](lean/Proof/FiniteTransfer.lean#L79), [`BD.Fair.transfer`](lean/Proof/FairTransfer.lean#L88), [`BD.Distance.transfer`](lean/Proof/DistanceTransfer.lean#L13), [`BD.Fair.transfer_of_square`](lean/Proof/FairTransfer.lean#L47) |

## Deterministic constructions

| Proof step | Lean declarations |
|---|---|
| Theorem B, §8 | [`BD.mixed_radix`](lean/Proof/MixedRadix.lean#L49), [`BD.finite_endpoint`](lean/Proof/MixedRadix.lean#L73) |
| §8 · Binary multiplication and the dummy coordinate | [`Presentation.DetRange.Orthogonal.gram`](lean/Presentation/Gram.lean#L66), [`Presentation.DetRange.Orthogonal.factor`](lean/Presentation/Gram.lean#L80), [`BD.balanced_block`](lean/Proof/Balanced.lean#L40), [`BD.Bundle.realize`](lean/Proof/Pack.lean#L56) |
| §8 · Digit bank, triangular system and final witness | [`Presentation.DetRange.assemble`](lean/Presentation/Horner.lean#L98), [`Presentation.DetRange.interval`](lean/Presentation/Horner.lean#L131), [`BD.signed_bank`](lean/Proof/Digits.lean#L83), [`BD.construct`](lean/Proof/Construct.lean#L18), [`BD.Constructed.pad`](lean/Proof/Construct.lean#L86), [`BD.finite_construction`](lean/Proof/Pack.lean#L68) |
| §§8, 10 · Tensor orders | [`Presentation.DetRange.paley_dot`](lean/Presentation/Gram.lean#L119), [`Presentation.DetRange.tensor_order`](lean/Presentation/Gram.lean#L145), [`BD.order_iff`](lean/Proof/HadamardOrder.lean#L53), [`BD.tensor_hadamard`](lean/Proof/HadamardOrder.lean#L56) |
| §9 · Explicit bound | [`Presentation.DetRange.full_range`](lean/Presentation/DyadicDet.lean#L82), [`BD.explicit_iff`](lean/Proof/Explicit.lean#L23), [`BD.explicit_endpoint`](lean/Proof/Explicit.lean#L33), [`BD.dyadic_spec`](lean/Proof/ExplicitRecipe.lean#L40), [`BD.explicit_witness`](lean/Proof/ExplicitRecipe.lean#L64) |
| Lemma 10.1 | [`BD.close_generators`](lean/Proof/Generators.lean#L78), [`BD.BasisPowers.approx`](lean/Proof/Density.lean#L44), [`BD.tensor_approx`](lean/Proof/Density.lean#L66), [`BD.tensor_density`](lean/Proof/Density.lean#L83) |
| §10 · Remainder allocation | [`BD.finiteTensor_iff`](lean/Proof/Recipe.lean#L40), [`BD.main_near`](lean/Proof/Recipe.lean#L63), [`BD.chunks_spec`](lean/Proof/Recipe.lean#L84), [`BD.recipe_spec`](lean/Proof/Allocation.lean#L84), [`BD.Allocation.log_bound`](lean/Proof/Splitting.lean#L82), [`BD.allocation_near`](lean/Proof/Deterministic.lean#L71) |
| §10 · Asymptotic lower bound | [`BD.eventually_achieved`](lean/Proof/Allocation.lean#L106), [`BD.deterministic_loss`](lean/Proof/Deterministic.lean#L119), [`BD.deterministic_asymptotic`](lean/Proof/Deterministic.lean#L127) |
| §10.3 · Exact allocation | [`BD.Tensor.reserve`](lean/Proof/TensorChoice.lean#L19), [`BD.Tensor.choice`](lean/Proof/TensorChoice.lean#L52), [`BD.Tensor.ceilings`](lean/Proof/TensorExact.lean#L18), [`BD.Tensor.selected`](lean/Proof/TensorExact.lean#L27), [`BD.Tensor.ratio`](lean/Proof/TensorExact.lean#L38) |
| §10.3 · Omitted orders and exact cost | [`BD.Tensor.cut_remainder`](lean/Proof/TensorChoice.lean#L73), [`BD.Tensor.decreasing`](lean/Proof/TensorTail.lean#L10), [`BD.Tensor.trim`](lean/Proof/TensorTail.lean#L26), [`BD.Tensor.dyadic_tail`](lean/Proof/TensorTail.lean#L72), [`BD.Tensor.bits_iff`](lean/Proof/TensorSchedule.lean#L19), [`BD.Tensor.total`](lean/Proof/TensorExact.lean#L50), [`BD.Tensor.unused`](lean/Proof/TensorExact.lean#L57) |
| §10.3 · Alternative mass estimate | [`BD.split_spec`](lean/Proof/Allocation.lean#L48), [`BD.allocated_lower`](lean/Proof/Deterministic.lean#L47), [`BD.Tensor.schedule`](lean/Proof/TensorSchedule.lean#L39), [`BD.Tensor.rounded`](lean/Proof/TensorSchedule.lean#L59), [`BD.Tensor.witness`](lean/Proof/TensorSchedule.lean#L68), [`BD.Tensor.loss`](lean/Proof/TensorSchedule.lean#L85), [`BD.Tensor.asymptotic`](lean/Proof/TensorSchedule.lean#L93) |
| §8 · Total size | [`BD.aux_cost`](lean/Proof/Solution.lean#L43), [`BD.prefix_cost`](lean/Proof/Solution.lean#L71), [`BD.mixed_radix`](lean/Proof/MixedRadix.lean#L49), [`BD.explicit_witness`](lean/Proof/ExplicitRecipe.lean#L64) |

## Hadamard comparison, limits and applications

| Proof step | Lean declarations |
|---|---|
| Sign normalization and upper bound | [`BD.gram_upper`](lean/Proof/GramBound.lean#L64), [`BD.sign_upper`](lean/Proof/Hadamard.lean#L22), [`BD.sign_binary`](lean/Proof/Signs.lean#L100), [`BD.binary_upper`](lean/Proof/Hadamard.lean#L38), [`BD.binary_attains`](lean/Proof/Hadamard.lean#L43) |
| Downward-distance bound | [`BD.signed_moments`](lean/Proof/Rademacher.lean#L27), [`BD.khintchine`](lean/Proof/Rademacher.lean#L59), [`BD.grow_sign`](lean/Proof/SignGrowth.lean#L79), [`BD.sign_growth`](lean/Proof/SignGrowth.lean#L117), [`BD.distance_bound`](lean/Proof/Distance.lean#L53) |
| Construction of sufficiently many orders | [`BD.Seq.Golay.mul`](lean/Proof/Golay.lean#L81), [`BD.Seq.Golay.ten`](lean/Proof/Ten.lean#L36), [`BD.Seq.golay_products`](lean/Proof/Ten.lean#L46), [`BD.Seq.Pieces.array`](lean/Proof/Pieces.lean#L64), [`BD.Seq.Pieces.hadamard`](lean/Proof/Transmit.lean#L95), [`BD.Seq.sparse_pieces`](lean/Proof/Sparse.lean#L38), [`BD.Seq.sublinear_exponents`](lean/Proof/Sparse.lean#L64), [`BD.subpower_orders`](lean/Proof/Subpower.lean#L52) |
| Explicit order search | [`BD.Seq.le_best`](lean/Proof/TenPowers.lean#L37), [`BD.Seq.best_spec`](lean/Proof/TenPowers.lean#L49), [`BD.Seq.best_approx`](lean/Proof/TenPowers.lean#L68), [`BD.Seq.summands_spec`](lean/Proof/Greedy.lean#L53), [`BD.Seq.summands_sparse`](lean/Proof/Greedy.lean#L58), [`BD.Seq.cost_bound`](lean/Proof/Greedy.lean#L85), [`BD.Seq.nearest_spec`](lean/Proof/GreedyOrder.lean#L18), [`BD.Seq.nearest_dense`](lean/Proof/GreedyOrder.lean#L51), [`BD.Seq.nearest_subpower`](lean/Proof/GreedyOrder.lean#L83) |
| Separate external implication | [`BD.nearest_order`](lean/Proof/OrderGaps.lean#L60), [`BD.DenseOrders.comparison`](lean/Proof/Corollary.lean#L18), [`BD.corollary_of_livinskyi`](lean/Proof/Corollary.lean#L40), [`BD.corollary_two`](lean/Proof/Subpower.lean#L84), [`BD.subpower_comparison`](lean/Proof/Subpower.lean#L102) |
| Same order is insufficient | [`BD.Entry.minor_bound`](lean/Proof/Obstruction.lean#L13), [`BD.M_strict`](lean/Proof/Obstruction.lean#L49), [`BD.no_same_order`](lean/Proof/Obstruction.lean#L65), [`BD.bStar_strict`](lean/Proof/Obstruction.lean#L72), [`BD.bStar_three`](lean/Proof/Obstruction.lean#L77) |
| Gaps below Hadamard maxima and the next order | [`BD.near_orthogonal`](lean/Proof/Near.lean#L62), [`BD.forbidden_band`](lean/Proof/NearBinary.lean#L52), [`BD.missing_predecessor`](lean/Proof/NearBinary.lean#L78), [`BD.no_thirty_one`](lean/Proof/NearBinary.lean#L94), [`BD.entry_divisor`](lean/Proof/NextOrder.lean#L13), [`BD.no_next_order`](lean/Proof/NextOrder.lean#L79), [`BD.one_extra_insufficient`](lean/Proof/NextOrder.lean#L92), [`BD.dyadic_obstruction`](lean/Proof/NextOrder.lean#L107) |
| Least orders | [`BD.any_entry`](lean/Proof/Minimum.lean#L23), [`BD.least_orders`](lean/Proof/Minimum.lean#L39), [`BD.least_comparison`](lean/Proof/Minimum.lean#L47), [`BD.least_asymptotic`](lean/Proof/Invert.lean#L92) |
| Kernel and prescribed total | [`BD.column_kernel`](lean/Proof/Column.lean#L23), [`BD.replaced_column`](lean/Proof/Column.lean#L46), [`BD.mixed_kernel`](lean/Proof/Column.lean#L57), [`BD.Rooted.positive`](lean/Proof/Positive.lean#L141), [`BD.prescribed_sum`](lean/Proof/Prescribed.lean#L118), [`BD.equal_subsets`](lean/Proof/SubsetSums.lean#L52), [`BD.prescribed_recipe`](lean/Proof/Prescribed.lean#L128), [`BD.prescribed_explicit`](lean/Proof/ExplicitRecipe.lean#L75) |

## Sampling and independent restarts

| Proof step | Lean declarations |
|---|---|
| Fresh finite samples | [`BD.Draw.sample_prob`](lean/Proof/Draw.lean#L53), [`BD.Draw.bind_prob`](lean/Proof/Draw.lean#L64), [`BD.Draw.bind_ge`](lean/Proof/Draw.lean#L77) |
| Concrete integer update count | [`BD.Trial.sampler`](lean/Proof/TrialRefresh.lean#L28), [`BD.Trial.initial_bound`](lean/Proof/TrialRefresh.lean#L69), [`BD.Trial.perturbation_bound`](lean/Proof/TrialRefresh.lean#L114), [`BD.Trial.schedule`](lean/Proof/TrialCost.lean#L22) |
| Weighted enlargement | [`BD.Trial.legal`](lean/Proof/TrialStep.lean#L28), [`BD.weighted_frequency`](lean/Proof/Frequency.lean#L28), [`BD.select_frequency`](lean/Proof/Selection.lean#L40), [`BD.Trial.step_bound`](lean/Proof/TrialStep.lean#L97), [`BD.Trial.halve_bound`](lean/Proof/TrialHalve.lean#L98), [`BD.Trial.reduce_bound`](lean/Proof/TrialReduction.lean#L64) |
| Last five columns and four rows | [`BD.single_frequency`](lean/Proof/ColumnPairs.lean#L106), [`BD.pair_frequency`](lean/Proof/ColumnPairs.lean#L66), [`BD.row_frequency`](lean/Proof/Fill.lean#L30), [`BD.Trial.cover_bound`](lean/Proof/TrialColumns.lean#L44), [`BD.Trial.fill_bound`](lean/Proof/TrialRows.lean#L79), [`BD.Trial.frame_bound`](lean/Proof/TrialFrame.lean#L98) |
| Acceptance and soundness | [`BD.Trial.run_bound`](lean/Proof/TrialAccept.lean#L71), [`BD.Trial.sound`](lean/Proof/TrialAccept.lean#L18), [`BD.Trial.signed`](lean/Proof/TrialCost.lean#L72) |
| Restarts | [`BD.Draw.misses_eq`](lean/Proof/Retry.lean#L26), [`BD.Draw.no_stall`](lean/Proof/Retry.lean#L35), [`BD.Draw.expected`](lean/Proof/Retry.lean#L40), [`BD.Trial.count`](lean/Proof/TrialCost.lean#L86), [`BD.Trial.sampled`](lean/Proof/TrialCost.lean#L105) |

### Independent flips, distance conditioning and bit counts

| Proof step | Lean declarations |
|---|---|
| Width | [`BD.Original.exact_plan`](lean/Proof/OriginalPlan.lean#L22), [`BD.Original.integer_plan`](lean/Proof/OriginalPlan.lean#L25), [`BD.Original.Plan.power`](lean/Proof/OriginalPlan.lean#L63), [`BD.Original.Plan.gain`](lean/Proof/OriginalPlan.lean#L75) |
| Independent samples | [`BD.Original.perturb_bound`](lean/Proof/OriginalDraw.lean#L19), [`BD.Original.columns_bound`](lean/Proof/OriginalDraw.lean#L31), [`BD.Original.rows_bound`](lean/Proof/OriginalDraw.lean#L75), [`BD.height_fixed`](lean/Proof/Completion.lean#L13), [`BD.Original.finish_bound`](lean/Proof/OriginalReport.lean#L24) |
| Rejection at each row | [`BD.Draw.firstHit_eq`](lean/Proof/Rejection.lean#L19), [`BD.Draw.firstHit_sum`](lean/Proof/Rejection.lean#L29), [`BD.Distance.rejection`](lean/Proof/Rejection.lean#L42) |
| Proposition C.1 | [`BD.Original.Plan.budget`](lean/Proof/OriginalReport.lean#L48), [`BD.Original.Plan.order_bound`](lean/Proof/OriginalReport.lean#L54), [`BD.Original.sound`](lean/Proof/OriginalReport.lean#L72), [`BD.Original.progress`](lean/Proof/OriginalSampler.lean#L23), [`BD.Original.probability`](lean/Proof/OriginalSampler.lean#L54), [`BD.Original.sampled`](lean/Proof/OriginalSampler.lean#L60) |
| Rational bounds on the flip probability | [`BD.Original.term_bounds`](lean/Proof/LogApprox.lean#L12), [`BD.Original.log_bounds`](lean/Proof/LogApprox.lean#L26), [`BD.Original.residual_bounds`](lean/Proof/LogApprox.lean#L54), [`BD.Original.log_split`](lean/Proof/LogApprox.lean#L66), [`BD.Original.budget_log`](lean/Proof/LogApprox.lean#L73), [`BD.Original.enclose`](lean/Proof/LogApprox.lean#L82), [`BD.Original.lower_step`](lean/Proof/LogApprox.lean#L109), [`BD.Original.upper_step`](lean/Proof/LogApprox.lean#L115), [`BD.Original.brackets`](lean/Proof/LogApprox.lean#L123) |
| Uniform fair words and persistence | [`BD.Original.window`](lean/Proof/BitCells.lean#L21), [`BD.Original.stable`](lean/Proof/BitCells.lean#L75), [`BD.Original.index_step`](lean/Proof/BitWords.lean#L11), [`BD.Original.uniform`](lean/Proof/BitWords.lean#L44), [`BD.Original.persistent`](lean/Proof/BitWords.lean#L49), [`BD.Original.frequencies`](lean/Proof/BitWords.lean#L77) |
| Single coin | [`BD.Original.tail_bound`](lean/Proof/BitCoin.lean#L14), [`BD.Original.accuracy`](lean/Proof/BitCoin.lean#L21), [`BD.Original.pending_sum`](lean/Proof/BitCoin.lean#L37), [`BD.Original.coin_law`](lean/Proof/BitCoin.lean#L55) |
| Whole perturbation | [`BD.Original.read_next`](lean/Proof/BitTable.lean#L42), [`BD.Original.all_prob`](lean/Proof/BitTable.lean#L50), [`BD.Original.mass_product`](lean/Proof/BitTable.lean#L58), [`BD.Original.table_law`](lean/Proof/BitTable.lean#L66), [`BD.Original.all_events`](lean/Proof/BitTable.lean#L88), [`BD.Original.truncated_eq`](lean/Proof/FiniteSampler.lean#L25), [`BD.Original.limit`](lean/Proof/FiniteSampler.lean#L39) |
| Proposition C.2 | [`BD.Original.tiny`](lean/Proof/BitTruncate.lean#L32), [`BD.Original.coin_floor`](lean/Proof/BitTruncate.lean#L42), [`BD.Original.coin_relative`](lean/Proof/BitTruncate.lean#L52), [`BD.Original.half_product`](lean/Proof/BitTruncate.lean#L21), [`BD.Original.mask_floor`](lean/Proof/BitTruncate.lean#L63), [`BD.Original.expectation_floor`](lean/Proof/BitTruncate.lean#L80), [`BD.Original.finite_probability`](lean/Proof/FiniteSampler.lean#L46), [`BD.Original.fixed_bits`](lean/Proof/FiniteSampler.lean#L55) |

## Supplementary deterministic construction

| Proof step | Lean declarations |
|---|---|
| Binary coefficients | [`BD.Cube.listing_exists`](lean/Proof/CubeOrder.lean#L23), [`BD.Cube.cancel_outside`](lean/Proof/CubeCoefficient.lean#L35), [`BD.Cube.choose_value`](lean/Proof/CubeCoefficient.lean#L90), [`BD.Cube.formula`](lean/Proof/CubeTriangular.lean#L65), [`BD.Cube.realize`](lean/Proof/CubeTemplate.lean#L36) |
| Product of cofactors | [`BD.Cube.decide_rows`](lean/Proof/CubeSelect.lean#L24), [`BD.Cube.choices`](lean/Proof/CubeSelect.lean#L52), [`BD.Cube.Template.rotated_det`](lean/Proof/CubeDet.lean#L79), [`BD.Cube.Template.unit_det`](lean/Proof/CubeDet.lean#L70), [`BD.Cube.large_cofactor`](lean/Proof/CubeDet.lean#L112), [`BD.Cube.extend_cofactor`](lean/Proof/CubeTransfer.lean#L12), [`BD.Cube.product_interval`](lean/Proof/CubeTransfer.lean#L61) |
| Integer sieve | [`BD.Sieve.density_range`](lean/Proof/CoprimeCount.lean#L81), [`BD.Sieve.weight_range`](lean/Proof/CoprimeCount.lean#L103), [`BD.Sieve.error`](lean/Proof/CoprimeEstimate.lean#L36), [`BD.Sieve.affine`](lean/Proof/CoprimeWindow.lean#L81) |
| Polynomial search length | [`BD.Sieve.band_multiples`](lean/Proof/PrimeBand.lean#L13), [`BD.Sieve.band_sum`](lean/Proof/PrimeBand.lean#L34), [`BD.Sieve.band_ratio`](lean/Proof/PrimeBand.lean#L70), [`BD.Sieve.Control.expand`](lean/Proof/BandCount.lean#L47), [`BD.Sieve.polynomial_count`](lean/Proof/BandInduction.lean#L28), [`BD.Sieve.polynomial_window`](lean/Proof/BandWindow.lean#L22) |
| Integer core | [`BD.Core.direction`](lean/Proof/CoreShift.lean#L45), [`BD.Core.choose_shift`](lean/Proof/CoreShift.lean#L69), [`BD.Core.crossing`](lean/Proof/Cross.lean#L29), [`BD.Core.leading_coprime`](lean/Proof/Core.lean#L49), [`BD.Core.adjusted`](lean/Proof/Core.lean#L68), [`BD.Core.complete_small`](lean/Proof/CoreBorder.lean#L69), [`BD.Core.encode_det`](lean/Proof/CoreEncode.lean#L69), [`BD.Core.encode_cof`](lean/Proof/CoreEncode.lean#L73), [`BD.Core.large_layer`](lean/Proof/Inner.lean#L76), [`BD.Core.trivial_layer`](lean/Proof/Inner.lean#L52) |
| Gain estimate | [`BD.Cube.weight_sum`](lean/Proof/CubeSums.lean#L57), [`BD.Cube.total`](lean/Proof/CubeSums.lean#L83), [`BD.Cube.Shape.space`](lean/Proof/CubeGains.lean#L48), [`BD.Cube.Shape.layers`](lean/Proof/CubeGains.lean#L61), [`BD.Cube.Shape.log_gain`](lean/Proof/CubeGains.lean#L131), [`BD.Cube.finite`](lean/Proof/CubeGains.lean#L136) |
| Allocation and integer rounding | [`BD.Cube.allocation`](lean/Proof/CubeSpace.lean#L31), [`BD.Cube.ready_eventually`](lean/Proof/CubeSpace.lean#L97), [`BD.Cube.Layout.room`](lean/Proof/CubeSpace.lean#L110), [`BD.Cube.Layout.bank`](lean/Proof/CubeSpace.lean#L116), [`BD.Cube.certificate_le`](lean/Proof/CubeCertificate.lean#L32), [`BD.Cube.certified`](lean/Proof/CubeCertificate.lean#L45), [`BD.Cube.certified_log`](lean/Proof/CubeCertificate.lean#L66) |
| First deterministic comparison | [`BD.Cube.Layout.comparison`](lean/Proof/CubeAsymptotic.lean#L12), [`BD.Cube.Layout.near`](lean/Proof/CubeAsymptotic.lean#L29), [`BD.Cube.certified_asymptotic`](lean/Proof/CubeAsymptotic.lean#L40), [`BD.Cube.deterministic_bound`](lean/Proof/CubeAsymptotic.lean#L54), [`BD.Cube.deterministic_hadamard`](lean/Proof/CubeAsymptotic.lean#L63) |
| Larger inner dimension | [`BD.Cube.Power.allocation`](lean/Proof/PowerSpace.lean#L51), [`BD.Cube.Power.threshold`](lean/Proof/PowerSpace.lean#L72), [`BD.Cube.Power.Plan.room`](lean/Proof/PowerSpace.lean#L91), [`BD.Cube.Power.Plan.bank`](lean/Proof/PowerSpace.lean#L104), [`BD.Cube.Power.Plan.shape`](lean/Proof/PowerGain.lean#L25), [`BD.Cube.Power.Plan.tail`](lean/Proof/PowerGain.lean#L36), [`BD.Cube.Power.Plan.certified`](lean/Proof/PowerGain.lean#L51) |
| Logarithmic error | [`BD.Cube.Shape.log_gain_at`](lean/Proof/CubeGains.lean#L95), [`BD.Cube.total_at`](lean/Proof/CubeSums.lean#L70), [`BD.Cube.certified_log_at`](lean/Proof/CubeCertificate.lean#L51), [`BD.Cube.Power.Plan.gain`](lean/Proof/PowerGain.lean#L57), [`BD.Cube.weighted_loss`](lean/Proof/CubeLoss.lean#L41), [`BD.Cube.Power.unused`](lean/Proof/PowerLoss.lean#L23), [`BD.Cube.Power.Plan.near`](lean/Proof/PowerScale.lean#L38), [`BD.Cube.Power.Plan.comparison`](lean/Proof/PowerScale.lean#L28), [`BD.Cube.Power.Plan.both`](lean/Proof/PowerConstruction.lean#L16) |
| Power saving | [`BD.Cube.Power.guaranteed_le`](lean/Proof/PowerConstruction.lean#L36), [`BD.Cube.Power.entry`](lean/Proof/PowerConstruction.lean#L43), [`BD.Cube.Power.constructive`](lean/Proof/PowerConstruction.lean#L49), [`BD.Cube.Power.certified`](lean/Proof/PowerConstruction.lean#L63), [`BD.Cube.Power.deterministic_bound`](lean/Proof/PowerConstruction.lean#L72), [`BD.Cube.Power.deterministic_hadamard`](lean/Proof/PowerConstruction.lean#L84) |
