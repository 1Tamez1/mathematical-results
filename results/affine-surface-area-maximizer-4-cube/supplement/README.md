# The maximal affine body of the four-dimensional cube

## Supplement to the [manuscript](../manuscript/affine-surface-area-maximizer-4-cube.pdf)

The notes below give the longer proofs and computational details. Each has its own notation and equation numbers. A reference such as “F22, (2)” means equation (2) of the note on the stationary body. In the lattice notes a bare reference to a related lattice note omits the prefix “Lat-”.

The following arguments lead to the main results.

1. [Contact geometry](C1-Contacts.md), [separation](W1-Separation.md) and [the leading term at a contact](T1-Tangent.md) give the boundary information needed for the comparison.
2. [The prescribed weight comparison](F14-PressureError.md) and [the tolerances for the trial gauge](F19-TrialTolerances.md) reduce the construction to estimates for an explicit function. [Bounds at the axes](F20-AxisEnd.md) and [bounds on the remaining panels](F21-TrialCheck.md) enter the [existence proof for a stationary body](F22-FixedRoot.md).
3. [The comparison with competitors](F23-CompactTest.md) separates [extreme ratios](F24-ExtremeRatios.md), [nearly equal weights](F25-EqualWeights.md) and [a neighbourhood of the axes](F26-Harmonic.md). [The final comparison](F27-Global.md) treats the remaining compact region and proves uniqueness and the quadratic bound. See the [programs, data and recorded outputs](../verification/certificates/README.md) for reproduction.
4. [Coalescence of stationary bodies](L1-Coalescence.md) is used for perturbations of the container. [The lattice counting argument](Lat-T1-Transfer.md) and [the result for random samples](CT1-Continuous.md) concern the two limit laws.

## Index

Several entries include extensions or alternative proofs. In the [boundary argument](Boundary.md) apply the [measurability correction](BoundaryErratum.md) throughout.

| Note | Title |
|---|---|
| [A1](A1-Analytic.md) | Analytic comparison bodies and the nullspace of the second variation |
| [AF1](AF1-AffineFlow.md) | Concavity of affine flow arrival times for all enclosed maximizers |
| [AF2](AF2-FlowPressure.md) | Pressure at time zero and the motion of flat contacts |
| [AF3](AF3-FlowStationarity.md) | First-order stationarity and affine normal flow in a convex container |
| [AF4](AF4-RegularContacts.md) | Regular pressure contacts and a quantitative comparison for feasible maps |
| [AF6](AF6-MovingPlanes.md) | Varying the normals of supporting planes and the canonical contact barycenter |
| [AP1](AP1-Projection.md) | A projective comparison for enclosed bodies and a rigidity test for competing projections |
| [B1](B1-AnalyticAll.md) | Analytic comparison families at every cube and simplex maximizer |
| [BM1](BM1-SupportBudget.md) | Prescribing the support pressure of affine area |
| [C1](C1-Contacts.md) | Facet contacts of affine area maximizers in boxes and simplices |
| [C2](C2-PressureAtoms.md) | Pressure atoms expose points and affine area maximizers in polytopes are strictly convex |
| [C3](C3-DiffuseContacts.md) | Higher integrability and single contacts almost everywhere for pressure |
| [C4](C4-GaugeEquation.md) | Variations of the gauge at rough stationary bodies and the exact pressure equation |
| [CT1](CT1-Continuous.md) | Conditioned iid hulls under converging containers and changing densities |
| [D1](D1-Difference.md) | Finite order of disagreement and a single sequence of tests at one cube contact |
| [F1](F1-Finite.md) | Finite support measurements controlling Hausdorff distance |
| [F3](F3-Frame.md) | A three-dimensional matrix test on the free boundary of the four-cube problem |
| [F10](F10-RayPressure.md) | A comparison on the weight simplex and the cost of retaining the vertex term |
| [F11](F11-ShiftedDual.md) | Comparing stationary bodies by shifting the logarithmic support before duality |
| [F12](F12-WeightTest.md) | Eliminating the target Hessian in the shifted dual comparison |
| [F13](F13-CapFlux.md) | A zero-integral correction to the upper tangent at the cube contacts |
| [F14](F14-PressureError.md) | An upper comparison with a prescribed weight and a pressure error bound |
| [F15](F15-TrialInverse.md) | From the local comparison to an invertible equation at a trial gauge |
| [F16](F16-TrialContinuation.md) | A residual criterion with local estimates in the fixed four-cube |
| [F17](F17-RayCoercivity.md) | Coercivity on the pressure equation from a three by three test |
| [F18](F18-FaceReduction.md) | A scalar comparison on the closed simplex of weights |
| [F19](F19-TrialTolerances.md) | Explicit tolerances for the four-cube trial |
| [F20](F20-AxisEnd.md) | Exact bounds up to the eight axes for one four-cube trial |
| [F21](F21-TrialCheck.md) | Pressure and physical derivative certificates for one four-cube trial |
| [F22](F22-FixedRoot.md) | A certified stationary body in the original four-cube |
| [F23](F23-CompactTest.md) | A bounded algebraic test against all rivals of the stationary four-cube reference |
| [F24](F24-ExtremeRatios.md) | Effective exclusion of extreme ratios at the stationary four-cube reference |
| [F25](F25-EqualWeights.md) | A certified neighborhood of equal weights in the four-cube comparison |
| [F26](F26-Harmonic.md) | Harmonic compression and entropy in the four-cube comparison |
| [F27](F27-Global.md) | The affine area maximizer in the four-dimensional cube |
| [G1](G1-FreeRegularity.md) | Regularity of free boundary patches in cubes and simplices |
| [H1](H1-ContactAll.md) | Uniform leading terms at cube and simplex contacts in all dimensions at least four |
| [J1](J1-Stationary.md) | Geometry and separation of first-order stationary bodies in a cube or simplex |
| [J2](J2-Critical.md) | Stationary bodies, finitely many critical values and a local increasing path |
| [J3](J3-Saddles.md) | Common coordinates and index restrictions at a merger of affine-area superlevels |
| [J4](J4-ConePass.md) | A lower stationary level even for connected maximizer families, and an asymmetric polytope test |
| [J5](J5-Morse.md) | Morse relations for affine area on the whole space of convex competitors |
| [J6](J6-IndexSupport.md) | The index at a stationary point which is not a local maximum |
| [K1](K1-Coefficients.md) | Contact expansions and finite tests in one projection for cubes and simplices |
| [L1](L1-Coalescence.md) | Coalescing stationary bodies for arbitrary walls near cubes and simplices |
| [M1](M1-Moving.md) | Moving the original facets of a cube or simplex |
| [M2](M2-Measurements.md) | Finite measurements in any projection and the multiplicity of nearby walls |
| [MP1](MP1-MountainPass.md) | A mountain-pass alternative for enclosed affine area |
| [MP2](MP2-SmoothTies.md) | Reducing arbitrary ties to smooth volume perturbations with a common source |
| [MP3](MP3-CompactDirections.md) | Compactness of second-variation directions under a lower affine mean curvature bound |
| [MP4](MP4-LimitDirection.md) | A limiting second-variation test for global uniqueness, including rough stationary bodies |
| [MP5](MP5-VolumeMoments.md) | Finite volume moments and comparison with all competitors in arbitrary convex containers |
| [MP8](MP8-PositiveDirection.md) | A strictly positive free second variation forces distinct global maximizers |
| [MP9](MP9-SecantTrace.md) | Pressure traces of near-tangent competitors and local stability at rough bodies |
| [N1](N1-Noncontainment.md) | No containment among four-dimensional cube maximizers |
| [NR1](NR1-Nonround.md) | Arbitrary perturbations of a nonround enclosure with a free region |
| [NS1](NS1-Nested.md) | Pressure injectivity and exclusion of nested maximizers in arbitrary walls under density hypotheses |
| [O1](O1-Crossing.md) | Crossing of nearby maximizers and tests for a nested pair |
| [OS1](OS1-OneSided.md) | One-sided stability of affine area on the whole free region |
| [P1](P1-Selection.md) | Selecting a cube maximizer by finitely many facets |
| [Q3](Q3-PlaneProjections.md) | Plane projections of normalized affine area in reciprocal coordinates |
| [Q4](Q4-SimplexEntropy.md) | Relative entropy and the affine area of an unconditional competitor |
| [QT1](QT1-SharpTails.md) | Sharp fixed-tolerance costs for hulls, sites and Wasserstein distance |
| [RD1](RD1-RadialDeterminant.md) | Radial variational inequality, curvature measure and regularity away from singular contact pressure |
| [RD2](RD2-InverseDensity.md) | Inverse determinant integrability and a stronger comparison for rough walls |
| [RD3](RD3-WeightedSections.md) | Positive curvature at weighted affine-area maxima by centered sections |
| [RL1](RL1-RollingRadius.md) | A rolling-radius estimate and supporting-plane variations in every dimension |
| [S1](S1-Stability.md) | Stability for all competitors and analytic structure of the maximizing family |
| [SC1](SC1-Stationary.md) | A stationary contact test against all convex competitors |
| [T1](T1-Tangent.md) | The leading term at a four-dimensional cube contact |
| [U1](U1-StabilityAll.md) | Sharp cost of breaking symmetry and power stability in cubes and simplices |
| [V1](V1-SelectionAll.md) | Selecting a specified maximizing body by asymmetric cuts in every dimension at least four |
| [W1](W1-Separation.md) | Separation by a patch of one projection and the eight contact singularities |
| [W2](W2-Obstacle.md) | A unique whole-space convex graph at the scale of a flat contact |
| [W5](W5-GraphHessian.md) | Absolute continuity of the graph Hessian and a quadratic bound for variations of slopes |
| [W6](W6-GraphPressure.md) | Prescribing pressure in the flat-contact graph problem |
| [WD1](WD1-WallDerivative.md) | Exact wall derivatives, pressure selection and the dimension of pressure ties |
| [WD2](WD2-PressureMoments.md) | Pressure and finite volume moments for different enclosing walls |
| [X1](X1-Transverse.md) | One-sided coercivity at flat contacts and transverse intersection of maximizers |
| [X2](X2-Facets.md) | Facet counts for selecting a stationary body and the optimal remaining area gain |
| [X3](X3-PolytopeTest.md) | When a stationary shape forces a polytopal tie |
| [X4](X4-SupportTest.md) | Support tests at zero positive index and an odd Taylor obstruction |
| [X5](X5-Sectors.md) | Affine area in sectors of one contact cap |
| [Z1](Z1-Balance.md) | Exact weighted balance for two cube or simplex maximizers |
| [Lat-B1](Lat-B1-Caps.md) | A lower bound on Hausdorff fluctuations from rational lattice layers |
| [Lat-G1](Lat-G1-Collars.md) | Generic convergence of the unrestricted lattice hull law |
| [Lat-L1](Lat-L1-LogBlocks.md) | A rank constraint on competing lattice limit shapes with coordinate symmetries |
| [Lat-R1](Lat-R1-Profiles.md) | Compactness on annuli at a flat wall contact |
| [Lat-R2](Lat-R2-Gauges.md) | Free points of enclosed affine-area maximizers in arbitrary dimension |
| [Lat-T1](Lat-T1-Transfer.md) | The standard-grid hull count in every fixed dimension |
| [Boundary](Boundary.md) | The compact root law and the singular part of a convex boundary |
| [BoundaryErratum](BoundaryErratum.md) | Measurability in the compact upper bound |
| [Compactness](Compactness.md) | Attainment, unbounded limits and a strict finite-distance gap |
| [Contact](Contact.md) | Contact pairs centered by affine area |
| [Corners](Corners.md) | Corners, small sections and regularity through dimension five |
| [Criterion](Criterion.md) | Exactly which walls select a given curvature image |
| [Elliptic](Elliptic.md) | A maximizer need not be of elliptic type |
| [Escape](Escape.md) | Gaussian convex position, outliers and a fixed-distance rate |
| [FourWall](FourWall.md) | Unique enclosed affine-area maximizer near ellipsoids in dimension four |
| [Global](Global.md) | Sharp Gaussian weighted affine area and stability |
| [Hessian](Hessian.md) | No singular Hessian for enclosed maximizers in any fixed dimension |
| [Inverse](Inverse.md) | Inverse moments and lower mass for arbitrary direction sets |
| [LatticeGlobal](LatticeGlobal.md) | All lattice polytopes and the enclosed affine-area law |
| [LatticeLocal](LatticeLocal.md) | Local pressure for all lattice polytopes |
| [Lines](Lines.md) | Relative compactness in all dimensions by directional curvature |
| [Local](Local.md) | The pressure of a paraboloid patch |
| [Origins](Origins.md) | Origin changes and compactness of relative gauge differences |
| [Product](Product.md) | Enclosed affine area for two orthogonal groups |
| [Projection](Projection.md) | Projection uniqueness and reflection symmetry without a smoothness assumption |
| [Revolution](Revolution.md) | Uniqueness inside any wall of revolution in fixed dimension |
| [Rigidity](Rigidity.md) | Positive curvature, shear averaging and reflection rigidity |
| [Sections](Sections.md) | Intrinsic cap estimates for enclosed affine-area maximizers |
| [Strip](Strip.md) | A local probability law from planar chains to full-dimensional surfaces |
| [Uniqueness](Uniqueness.md) | Unique enclosed affine-area maximizer in three dimensions |
| [Variable](Variable.md) | Stability and uniqueness for arbitrary walls near ellipsoids in every fixed dimension |
| [Wulff](Wulff.md) | Supporting-plane variations at rough enclosed maximizers |
