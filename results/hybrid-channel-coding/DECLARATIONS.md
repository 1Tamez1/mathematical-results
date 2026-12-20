# From the papers to the Lean declarations

Each entry links to its defining module. Names omit the common `Channel.` prefix.

## Full paper

| Topic | Lean declarations |
|---|---|
| 1 · Coding problem | [`Domain.main`](lean/Channel/Conclusion.lean#L11), [`Domain.theorem_one`](lean/Channel/Domain.lean#L144) |
| 1 · Exceptional law | [`formula_criterion`](lean/Channel/Statement.lean#L77), [`Cubical.positive`](lean/Channel/DirectRates.lean#L36) |
| 2 · Phase changes | [`corollary_two`](lean/Channel/Power.lean#L80), [`Phases.corollary_limit`](lean/Channel/ExponentLimit.lean#L41) |
| 3 · Overlap | [`Lattice.theorem_three`](lean/Channel/InfiniteOverlap.lean#L143), [`Cubical.theorem_three`](lean/Channel/DirectOverlap.lean#L70) |
| 4 · A large coefficient | [`Lattice.lemma_four`](lean/Channel/InfiniteOverlap.lean#L124), [`Cubical.direct_four`](lean/Channel/DirectPeel.lean#L96) |
| 5 · Vertex counts | [`Overlap.lemma_five`](lean/Channel/LemmaFive.lean#L53), [`Overlap.box_exceptional`](lean/Channel/BoxWindow.lean#L94) |
| 6 · A null exception | [`proposition_six`](lean/Channel/ScalarZero.lean#L29), [`scalar_zero`](lean/Channel/ScalarZero.lean#L47) |
| 7 · Modulus | [`Modulus.theorem_seven`](lean/Channel/TheoremSeven.lean#L13), [`Modulus.total_orders`](lean/Channel/ScalarOrders.lean#L19) |
| 8 · Rank and side | [`Query.theorem_eight`](lean/Channel/RankSlice.lean#L73), [`ScalarQuery.rank_orders`](lean/Channel/ScalarRank.lean#L54) |
| 9 · Skeletons | [`Skeleton.theorem_nine`](lean/Channel/TheoremNine.lean#L37), [`Skeleton.projected_point`](lean/Channel/PointOverlap.lean#L74) |
| 10 · Shared seeds | [`theorem_ten`](lean/Channel/TestMinimum.lean#L65), [`all_dimensions_test`](lean/Channel/AllTests.lean#L40) |
| 11 · Finite inequality | [`lemma_eleven`](lean/Channel/LemmaEleven.lean#L79), [`Cubical.direct_converse`](lean/Channel/DirectCost.lean#L57) |
| 12 · Upper family | [`lemma_twelve`](lean/Channel/Certified.lean#L66), [`exact_seed_family`](lean/Channel/ExactSeeds.lean#L33) |
| Probability vectors | [`Simplex.uniform_simplex`](lean/Channel/Simplex.lean#L37), [`ScalarQuery.simplex_orders`](lean/Channel/ScalarSimplex.lean#L70) |
| Bits and example | [`Domain.bit_cost`](lean/Channel/BitCost.lean#L38), [`Phases.example_limit`](lean/Channel/FourTwo.lean#L68) |
| Polynomial code | [`Evaluation.positive`](lean/Channel/PolyOrders.lean#L110), [`Evaluation.direct_eq`](lean/Channel/DirectDecode.lean#L50) |
| Explicit algorithm | [`Arithmetic.algorithm`](lean/Channel/Algorithm.lean#L41), [`Arithmetic.real_algorithm`](lean/Channel/Algorithm.lean#L30) |
| Arbitrary readings | [`Arithmetic.Refines.literal`](lean/Channel/MachineCube.lean#L20) |
| Direct folding | [`Unroll.algorithm`](lean/Channel/LiftAlgorithm.lean#L33), [`Unroll.Setup.restore`](lean/Channel/LiftInverse.lean#L24) |
| One-symbol expansion | [`Roll.plateau`](lean/Channel/TurnOrders.lean#L56), [`Roll.one_symbol`](lean/Channel/TurnBudget.lean#L62) |
| A fiber of large content | [`Waist.waist`](lean/Channel/Waist.lean#L75), [`Waist.hausdorff_waist`](lean/Channel/Content.lean#L98) |
| Connected fiber | [`Crossing.spanning`](lean/Channel/Spanning.lean#L95), [`Crossing.codimension_one`](lean/Channel/OneLess.lean#L88) |
| Exact scalar bound | [`Square.uniform_code`](lean/Channel/SquareExact.lean#L46), [`Square.two_dimensions`](lean/Channel/SquareExact.lean#L65) |
| Scalar rounding | [`Harper.fiber`](lean/Channel/ScalarEdge.lean#L58), [`Harper.exact`](lean/Channel/ScalarCentral.lean#L34) |
| Two finite optima | [`ScalarPlan.closed`](lean/Channel/ScalarCriterion.lean#L37), [`ScalarPlan.exact`](lean/Channel/ScalarCriterion.lean#L57) |
| Small cubes | [`ScalarPlan.four_gap`](lean/Channel/FourGap.lean#L71), [`Quarter.exact`](lean/Channel/QuarterGap.lean#L28) |
| Equal dimensions | [`Packing.equal`](lean/Channel/EqualAxes.lean#L38), [`Packing.volume_limit`](lean/Channel/Displace.lean#L96) |
| Packing equality | [`Saturation.criterion`](lean/Channel/FullCriterion.lean#L41), [`Saturation.three`](lean/Channel/FullBoundary.lean#L40) |
| An exact bit | [`Planar.exact_bit`](lean/Channel/ExactBit.lean#L51), [`Minimal.announce`](lean/Channel/MarkOrders.lean#L13) |
| Borel certificates | [`Joint.product`](lean/Channel/Pointwise.lean#L44), [`Domain.Pointwise.select`](lean/Channel/Coupled.lean#L78) |
| Public minima | [`Domain.public_main`](lean/Channel/PublicCube.lean#L70), [`sharp_entropy`](lean/Channel/Entropy.lean#L88) |
| Exact integer test | [`Sample.integer_iff`](lean/Channel/IntegerTest.lean#L58), [`Sample.guarantee`](lean/Channel/RationalTest.lean#L48) |
| Test resolution | [`Regular.grid_order`](lean/Channel/GridOrder.lean#L85) |
| Prescribed seeds | [`Seed.discrete_order`](lean/Channel/SeedWeights.lean#L56), [`Seed.least_support`](lean/Channel/SeedThreshold.lean#L106) |
| Actual failure | [`Domain.borel_fixed`](lean/Channel/NullCode.lean#L85), [`Domain.bad_for_law`](lean/Channel/NullCode.lean#L16) |
| Uninformed receiver | [`Domain.receiver`](lean/Channel/ReaderOrders.lean#L70), [`Domain.receiver_test`](lean/Channel/ReaderTest.lean#L12) |
| Pairwise criterion | [`Domain.budget_pairs`](lean/Channel/Compatible.lean#L70), [`Domain.viewed_iff`](lean/Channel/SeedView.lean#L51) |
| Measurable rules | [`Domain.one_borel_rule`](lean/Channel/TagChoice.lean#L51), [`Domain.fixed_ends`](lean/Channel/FixedEnds.lean#L27) |
| One analog signal | [`Fixed.orders`](lean/Channel/FixedOrders.lean#L64), [`Fixed.hard_test`](lean/Channel/FixedTest.lean#L28), [`Fixed.exact_test`](lean/Channel/FixedTest.lean#L73) |
| Selecting by law | [`Domain.Pointwise.weak`](lean/Channel/PolicyWeak.lean#L12), [`Domain.policies`](lean/Channel/PolicyOrders.lean#L44) |
| Seed laws and fair bits | [`Domain.light_sources`](lean/Channel/FairSeed.lean#L66), [`Arithmetic.algorithm_bits`](lean/Channel/FairProgram.lean#L47) |
| General modulus | [`Modulus.Gauge.orders`](lean/Channel/GaugeOrders.lean#L29) |
| Scalar seed count | [`Modulus.Seeded.messages`](lean/Channel/ScalarLinear.lean#L65), [`Modulus.Seeded.lip_least`](lean/Channel/ScalarLimit.lean#L48) |
| Intrinsic rank | [`Query.Subdivision.intrinsic`](lean/Channel/Subdivision.lean#L77) |

## Central-proof paper

| Topic | Lean declarations |
|---|---|
| 1 · Coding and orders | [`Domain.theorem_one`](lean/Channel/Domain.lean#L144), [`formula_criterion`](lean/Channel/Statement.lean#L77) |
| Fixed law and counting | [`grid_lower`](lean/Channel/Lower.lean#L72), [`positive`](lean/Channel/Positive.lean#L63) |
| 3 · Overlap | [`Lattice.theorem_three`](lean/Channel/InfiniteOverlap.lean#L143), [`Cubical.theorem_three`](lean/Channel/DirectOverlap.lean#L70) |
| 4 · A large coefficient | [`Lattice.lemma_four`](lean/Channel/InfiniteOverlap.lean#L124), [`Cubical.direct_four`](lean/Channel/DirectPeel.lean#L96) |
| 5 · Vertex counts | [`Overlap.lemma_five`](lean/Channel/LemmaFive.lean#L53), [`Overlap.box_exceptional`](lean/Channel/BoxWindow.lean#L94) |
| 11 · Finite inequality | [`lemma_eleven`](lean/Channel/LemmaEleven.lean#L79), [`Cubical.direct_converse`](lean/Channel/DirectCost.lean#L57) |
| Scale extraction | [`limits_conversion`](lean/Channel/WindowIff.lean#L86), [`Cubical.positive`](lean/Channel/DirectRates.lean#L36) |
| 12 · Upper family | [`lemma_twelve`](lean/Channel/Certified.lean#L66), [`exact_seed_family`](lean/Channel/ExactSeeds.lean#L33) |
| Borel implementation | [`table_borel`](lean/Channel/Borel.lean#L34), [`Shared.worst`](lean/Channel/Average.lean#L44) |
| Extra coordinates | [`expansion`](lean/Channel/Expansion.lean#L95), [`expansion_upper`](lean/Channel/Expansion.lean#L76) |
| 6 · A null exception | [`proposition_six`](lean/Channel/ScalarZero.lean#L29), [`noiseless_one`](lean/Channel/Rays.lean#L84) |
| Single fiber | [`Waist.waist`](lean/Channel/Waist.lean#L75), [`Waist.hausdorff_waist`](lean/Channel/Content.lean#L98) |
| 2 · Phase changes | [`corollary_two`](lean/Channel/Power.lean#L80), [`Phases.corollary_limit`](lean/Channel/ExponentLimit.lean#L41) |
| Moving sensitivity | [`Phases.varying_limit`](lean/Channel/ExponentLimit.lean#L48), [`Phases.all_limit`](lean/Channel/UniformPowers.lean#L64) |
| Selection for one law | [`Domain.Pointwise.select`](lean/Channel/Coupled.lean#L78) |
| 10 · Shared seeds | [`theorem_ten`](lean/Channel/TestMinimum.lean#L65), [`all_dimensions_test`](lean/Channel/AllTests.lean#L40) |
| Entropy and test limits | [`sharp_entropy`](lean/Channel/Entropy.lean#L88), [`no_countable_test`](lean/Channel/CountableTest.lean#L87) |
| Probability vectors | [`Simplex.uniform_simplex`](lean/Channel/Simplex.lean#L37), [`Simplex.strict_one`](lean/Channel/SimplexStrict.lean#L13) |
