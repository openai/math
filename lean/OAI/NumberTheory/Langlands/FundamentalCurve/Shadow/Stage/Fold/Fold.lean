module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.ShadowFold

/-! # A fold is realized over the stack -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold

open Sites CategoryTheory

variable {W k : Type} [CommRing k] {P : Pool W}
  {M : Type} {m : M → Model k P} {B : Stage m}

/-- Fold arrow on the chart. -/
theorem exists_arrow (f : B.Fold) :
    ∃ a : B.origin ⟶ B.origin, coeff (baseMap a) = f.map := by
  obtain ⟨q, r, e⟩ := f.compare
  let base : B.origin.base ⟶ B.origin.base := (CommAlgCat.ofHom f.map).op
  obtain ⟨a, ⟨_, ha⟩, _⟩ := IsPrest.cartesian (B.recordChart.step q) (B.recordChart.step r) base
    (by
      rw [Record.Chart.base_step, Record.Chart.base_step]
      apply Quiver.Hom.unop_inj
      ext x
      exact (e x).symm)
  exact ⟨a, by rw [ha]; rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold
