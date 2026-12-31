module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.WardAdds
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.Euler.Taylor

/-! # Euler invariance in a ward -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

open CategoryTheory DG Lab

private theorem isIso {C : TriCat.{0}} (P : Price C)
    {X Y : C} (f : X ⟶ Y)
    (h : (∃ g, f ≫ g = 𝟙 _) ∧ ∃ i : Y ⟶ X, ∃ j, i ≫ j = 𝟙 _) :
    IsIso f := by
  obtain ⟨⟨g,s⟩,i,j,r⟩ := h
  obtain ⟨Z,_,t⟩ := C.cone f
  obtain ⟨e,_⟩ := t.iso_biprod s
  have l : P.mass Y ≤ P.mass X := P.mass_le_of_retract ⟨i,j,r⟩
  rw [P.mass_iso e,P.mass_biprod] at l
  exact t.iso₁ (P.mass_eq_zero_iff.mp (by linarith [P.mass_nonneg Z]))

variable {C : DGCat.{0}} [Stable C] {E : Type} [AddCommMonoid E] {m : E → Mark C}
    {ι : Type} {L : Lab ι} {P : L.Chart C.triCat} [Finite ι]

public theorem Adds.diff_zero {dim} (r : Adds m) {d e} (h : Dom d e) {X}
    (s : (m e).Ward X) (b : P.Bench dim) {v} (t : (m d).Translates P v) :
    Euler.diff (Euler.dir (rc v)) (P.χ X) = 0 := by
  have := isIso (P.price L.base) ((m d).arrow X) (r.retract h s)
  rw [← Euler.shiftBy_eq_iff]
  apply L.ext_on_tube
  intro z hz
  have hw : z - rc v ∈ L.tube := by simpa [mem_tube]
  rw [Euler.eval_shiftBy, ← sub_eq_add_neg, ← neg_sub z, ← b.charge hw,
    ← (t.display b hz).charge,b.charge hz,
    ← b.χ_iso (asIso ((m d).arrow X))]

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
