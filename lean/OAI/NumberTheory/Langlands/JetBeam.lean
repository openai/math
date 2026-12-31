module

public import OAI.NumberTheory.Langlands.JetInfo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Beam
public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.LevelStage

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # Slot jets as scaled beams -/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

section
variable {k : Type} [Field k] {R S : Arith}

private theorem scalar_bundle (s : k →+* R.k) (a : k) (X : R.Bundle) :
    X.map X (tScalar (R.kEnd (s a)) X.obj) = R.genericScalar s a X.gen := by
  rw [genericScalar, Bundle.map_eq_iff]
  erw [R.ηT.map_tScalar, tScalar_nat]

private theorem between (s : k →+* R.k) (t : k →+* S.k)
    (m : AddMap R S)
    (h : ∀ a X, m.c.map (tScalar (R.kEnd (s a)) X) = tScalar (S.kEnd (t a)) (m.c X)) :
    Between s t m := by
  intro a X
  rw [← scalar_bundle, ← m.bundle_map, h]
  exact scalar_bundle _ _ _

end

namespace FundamentalCurve.HStage.JetInfo

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces B.R} {r : ℝ} {t : Tape P r} {l : t.Label G}
  {m : Sample P G} {w : ℝ} {f : Profile G}

theorem beam (L M : T.Level)
    (h : (L.stage false).JetInfo (M.stage false) l m w f)
    (hm : 0 < f.mass) (hn : 0 < f.moment) :
    Beam L.scalarHom M.scalarHom
      ((L.stage false).jet (M.stage false) l m w 0 f)
      (t.mult * f.mass) (f.moment / f.mass)
      ((l.slots.slot w f).deg / (t.mult * f.mass)) := by
  have hr := mul_pos h.mult_pos hm
  exact
    { rp := hr
      cp := div_pos hn hm
      between := between _ _ _ (fun a => h.scalar (B.R.scalarsN a))
      rank := h.rank
      deg := by
        rw [mul_div_cancel₀ _ hr.ne', mul_assoc _ f.mass, mul_div_cancel₀ _ hm.ne']
        exact h.affine }

end FundamentalCurve.HStage.JetInfo
end OAI.NumberTheory.Langlands
