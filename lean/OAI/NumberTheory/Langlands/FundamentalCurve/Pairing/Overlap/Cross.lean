module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! # Two arrows integral on complementary parts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}
variable {P Q : R.G}

/-- Integrality on two parts together generating the base form. -/
def Cross (U : Form P) (f g : Mor P P) : Prop :=
  ∃ X Y : Form P, IsLUB {X, Y} U ∧ X.Integral U f ∧ Y.Integral U g

namespace Cross

private lemma turn_le (i : IsoA P Q) (X : Form P) (Y : Form Q) :
    X.reframe i ≤ Y ↔ X ≤ Y.reframe i.symm := by
  rw [Form.reframe_le_iff,Form.le_reframe_iff]
  rfl

private lemma join (i : IsoA P Q) {X Y U : Form P} (h : IsLUB {X, Y} U) :
    IsLUB {X.reframe i,Y.reframe i} (U.reframe i) := by
  have x : X ≤ U := h.1 (by simp)
  have y : Y ≤ U := h.1 (by simp)
  constructor
  · rintro _ (rfl|rfl)
    · exact Form.reframe_mono x _
    · exact Form.reframe_mono y _
  · intro Z hz
    apply (turn_le ..).mpr
    apply h.2
    rintro _ (rfl|rfl)
    all_goals exact (turn_le ..).mp (hz (by simp))

private lemma shift (i : IsoA P Q) {f : Mor P P} {f' : Mor Q Q}
    {X U : Form P} (h : X.Integral U f)
    (c : f ≫ₐ i.hom = i.hom ≫ₐ f') :
    (X.reframe i).Integral (U.reframe i) f' := by
  have e := (X.integral_reframe_inv i).seq (h.seq (U.integral_reframe_hom i))
  rwa [c, ← Mor.seq_assoc, i.inv_hom, Mor.aid_seq] at e

theorem reframe {U : Form P} {f g : Mor P P} (h : Cross U f g)
    (i : IsoA P Q) {f' g' : Mor Q Q}
    (c : f ≫ₐ i.hom = i.hom ≫ₐ f')
    (d : g ≫ₐ i.hom = i.hom ≫ₐ g') :
    Cross (U.reframe i) f' g' := by
  obtain ⟨_,_,j,h₁,h₂⟩ := h
  exact ⟨_,_,join i j,shift i h₁ c,shift i h₂ d⟩

end Cross
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
