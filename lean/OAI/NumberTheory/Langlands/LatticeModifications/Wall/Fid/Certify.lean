module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.APIs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Total

/-!
# Conditional calibration
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space
open scoped Flume

variable [Flume] {R : Roster} {S : Shape R}

lemma Certified.of_model {C : Cadastre S}
    (rate : RateFormula C)
    (model : ∀ {O : Layer S} {P : Payload R.k} {M : Farm O} {W : M.Skiff P} {D : Setting R}
      (r : Reading D O) {ν : D.Trace},
      W.Valid → M.special.gd.Tiled → D.Balanced ν →
      Calibrated C r ν W (W.revenue (r.rate ν))) : Certified C where
  rate := rate
  model := model
  belt h h' _ hν X := model X.r (h'.skiff X) (h.policy.day X).tiled hν
  vault {A f F} h _ hν i := model (F.X i).r (h.skiff i) (h.solid.policy.day i).tiled hν
  epoch {A r} h {e ν} he X := by
    obtain ⟨f,eq⟩ := h.takes he
    rw [eq]
    exact model X.r (f.skiff X) (e.armed.policy.day X).tiled (h.average he).toBalanced

variable [ChartDimAPI R.k] [ECyAPI R.k] [Brooke.Sound R]
  [GD.TileAPI R.k] [Cup.API R.k]
  [S.RateAPI] [RowsAPI R.k] [R.Valid] [Reading.Steam R.k] [WeightAtlasAPI R] [BrookeAPI R]
  [S.BedAPI] [S.Canvas] [S.OrbitLaw]

/-- Audit, relative to any correct criterion for framing the effective point. -/
public theorem certify {C : Cadastre S} (hc : C.Valid) : Certified C := by
  have rate : RateFormula C := by
    constructor
    · intro D O _ r ν ho hν
      exact facts hc ho (Shape.RateAPI.rated r ho hν)
    · intro D O _ r ν X H f n z ls ho hν
      exact computes hc ho (Shape.RateAPI.rated r ho hν) z ls
  exact .of_model rate (fun _ _ h ht hν => geometric hc h ht hν)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
