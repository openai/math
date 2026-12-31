module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flywheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Wick

/-!
# Wicks at Era stations

The fuel supply on one faster system, when that system is an
Illumination station. Any qualified view at the station will do.
Motor uses ordinary horizontal evaluation at this view,
and box issued by the grid (`activation`).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG Calibration Emission Supply PIT
open scoped Ac
variable [Serre.Available.{0}] [Db.Law]

structure Torch : Prop where
  wick {I : Type} {U : UFrame I}
    {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O}
    {e : Spool f U} (k : Mount e g) (r : Lens g) {a : O.Scope} (u : a.Open)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    (band : (r.album a).Band p) (b : Budget)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {j : TFun N f.H} :
    f.Bright → Lively g → Greeting j → j.HC →
    ∀ z ∈ O.L.tube,
    let P := O.venue.P.price z
    band.Fits b P →
    Wick ((k.setup r u).motor band b P) (dir (k.invite j) P)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
