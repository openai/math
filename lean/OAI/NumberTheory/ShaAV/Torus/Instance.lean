module
public import OAI.NumberTheory.ShaAV.Torus.Uniform
import OAI.NumberTheory.ShaAV.Smooth.ParamsLinear
import OAI.NumberTheory.ShaAV.PV.Proper

/-!
# Complex torus guide

The torus facts used in this formalization are proved directly; no general
Lie group theory needed. Main interfaces:

* `TorusKit` in `API`: identify an AV with the real torus in 2g coordinates
  by an additive equivalence whose inverse is continuous into the Zariski
  topology. In particular:
  * Divisibility (`AV.nsmul_surjective`).
  * Nontriviality equivalent to g positive (`AV.g_pos_iff`).
  * n-torsion grid isomorphism and cardinal n^(2g)
    (`AV.torsionEquiv`, `AV.torsion_card`; n positive).
  * ℓ-power torsion Zariski dense (`AV.dense_torsion`; ℓ > 1).
* `ArchTorusKit` in `Arch`: for an AV defined over a number field,
  torus coordinates at each archimedean world (`AV.torus`).
  Two-sided comparison of torus sup distance with chord, by a constant
  uniform over worlds and point pairs (`AV.torus_dist_le`,
  `AV.chord_le_torus`).
* See also `Division` (algebraicity).

Proof map:

* `Euclidean`: usual topology on a classical PV via its affine charts.
  Compactness via representatives of norm one and the cut equations.
  `Add`: regular maps locally extend to analytic functions in affine
  coordinates. On AVs, translation compares chord locally at the diagonal.
* `Chart`: the complex disc near zero provides a local coordinate chart.
  Strict differentiability of addition in affine coordinates controls
  the mixed increment (difference of differences), giving an additive
  defect little-o of the second input.
* `Exp`: elementary exponential from such a chart. For tangent vector v
  take n times the point of coordinates v/n, then an ultralimit as n grows.
  Iterating the chart defect estimate shows:
  * The finite-n maps have additive defect tending to zero (n times a
    point of coordinates o(1/n)).
  * For v small, the value stays in the chart, with coordinates close to v
    in relative error.
  Thus exp is a continuous homomorphism with strict derivative identity in
  coordinates, so open with discrete kernel.
* `Uniform`: surjectivity via finite index, properness, irreducibility.
  `Lattice`: obtain torus coordinates via a lattice basis of periods;
  distance to zero is locally comparable with chart norm.
  Thus, in `Uniform`, compare torus distance with chord by the local
  estimates and compactness.
* `Conj`, `Transport`: uniform constants via conjugating the AV; up to
  Galois transport of points, only finitely many comparisons are needed.
  Recover equality of dimensions of conjugates from 2-torsion size.
-/

public section

namespace SAV.Torus

theorem baseUniform [DiscKit] : BaseUniform :=
  uniform AV.params_nonempty (fun _ _ h => h.isClosed_range)

instance [DiscKit] : TorusKit := baseUniform.kit

instance [DiscKit] : ArchTorusKit := baseUniform.archKit

end SAV.Torus
