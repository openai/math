module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Torch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Ignited

/-!
# Fuel through an intermediate horizontal category

Broader version of `Torch`. Suppose one accelerates to another
Era station whose horizontal level `f.H` is larger than the
measurement category `H`. We ask for HC from the neutral level only to
`H`; and the neutral qualification (`Greeting`) at this Era (neutral to
`f.H`, through `H`). This certifies fuel from the same direction space,
enough for powering regardless of completeness. With a complete price
it also certifies the actual probe-of-deformation style of fast
reading at this component.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG Calibration Emission Supply PIT
variable [Serre.Available.{0}] [Db.Law]

variable {H : Ac.{0}} [Tensor H]

section

variable {I : Type} {U : UFrame I} {f : Starlight} {F : Face}
  {m : f.records I} {O : Objective (f.years I) U F m} {g : Focus O}
  {e : Spool f U} (k : Mount e g) (r : Lens g) {a : O.Scope} (u : a.Open)
  {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
  (band : (r.album a).Band p) (b : Budget) (P : Price O.C) (j : TFun H f.H)

/-- Device at a band, viewed over H. -/
abbrev nozzle : Device H (p.format b) O.C where
  price := P
  coeff := _
  action := k.invite j
  coeffAction := ActionA.restrict _ (j.seq (U.rankedDiagT f.H))
  screen := band.raster.screen b
  boxData := (((k.setup r u).boxMod band b).promote.restrict _).toModData
  seed := ((k.setup r u).motor band b P).seed
  one := ((k.setup r u).motor band b P).one

end

variable (H) [Abel H] [Measured H]

structure Beacon : Prop where
  validate {I : Type} {U : UFrame I}
    {f : Starlight} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {g : Focus O}
    {e : Spool f U} (k : Mount e g) (r : Lens g) {a : O.Scope} (u : a.Open)
    {ι : Type} [Finite ι] {dims : ι → ℕ} {p : Panel dims}
    (band : (r.album a).Band p) (b : Budget)
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N] [AllLengths N]
    {i : TFun N H} {j : TFun H f.H} :
    Current H → Lively g → Greeting (i.seq j) → i.HC →
    ∀ z ∈ O.L.tube,
    let P := O.venue.P.price z
    let V := dir (k.invite (i.seq j)) P
    (band.raster.screen b).Projects P →
    Wick (nozzle k r u band b P j) V ∧ (P.Complete → Rekindling (k.invite j) P V)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
