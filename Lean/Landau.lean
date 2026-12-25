module

public import Landau.PaperEntropy
public import Landau.KernelScale
public import Landau.InfiniteStart
public import Landau.AppendixTable
public import Landau.StochasticResults

/-!
# Landau–Maxwell

The raw statement is in `Landau.PaperStatement`, the proof of the
exponential decay and the rational comparison in `Landau.Paper`, and the
results in measure and stochastic form in `Landau.Results` and
`Landau.StochasticResults`. The elementary density theorem does not depend
on the stochastic realization or the determinant checks in
`Landau.AppendixTable`. Run `lake env lean Audit.lean` after building.

## Numbers in comments

Comments in the internal modules cite equations and sections of a working
manuscript that is not included in this repository. They are unrelated to
the numbering of the cited arXiv papers. The list below gives the matching
declarations, with the prefix `Landau.` omitted.

* (2): `Velocity.Density.collision_eq`
* (3): `Paper.no_wait`
* (3a): `Paper.comparison`
* (5): `Velocity.phi`
* (6): `Velocity.StaticHypotheses.estimate`
* (7): `Velocity.Regular.identity_seven`
* (8): `Velocity.Rotation.spherical_estimate`
* (9): `Coordinate.planeCost`, bounded in module `Landau.Pair`
* (10): `Coordinate.Slice.estimate_ten`
* (12): `Fourier.spectralB`, `Fourier.spectralM`, `Fourier.spectralG`
* (13): `Velocity.planar_spectral_estimate`
* (14), (17): `Plane.Moments`, with the fields in `Velocity.Regular.fields`
* (15): `Plane.Moments.phi`
* (19): `Plane.Moments.exact_identity`
* (20): `Velocity.local_identity`
* (21): `Velocity.MomentFlow.energy_identity`
* (22): `Velocity.DifferentialEstimate`
* (23): `Velocity.Radial.Fraction.production_ratio`
* (24): `Paper.entropy_law`
* (25): `Velocity.Atom.Cloud.short_time`
* (26): `Velocity.Walk.universal_realization`
* (27): `Velocity.Atom.Cloud.line_sde`
* (28): `Velocity.supremum_bounds`
* Section 2: `Velocity.StaticHypotheses`, `Velocity.Regular`
* Section 3: `Angular.Moments.dissipation`
* Section 4: `High.section4_estimate`
* Section 9: `Dynamics.integrated_balance_decay`
* Section 10: `Paper.Clocked.exponential`, `Paper.unscaled_bound`
* Section 11: `Velocity.MeasureEstimates`
* Sections 12 and 13: `Velocity.Atom.Cloud.stochastic_limits`
* Appendix A: `Plane.appendix_table`
-/
