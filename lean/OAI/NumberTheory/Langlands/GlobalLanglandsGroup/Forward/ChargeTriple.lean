module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Charge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charge

/-! Charge target applies to determinant triples of P5. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open ArithmeticShtukas SatakeEq CategoryTheory

universe u

private lemma iso {C : TriCat} {y : C → ℂ} (h : IsCharge y)
    {a b : C} (e : Nonempty (a ≅ b)) : y a = y b := by
  obtain ⟨e⟩ := e
  obtain ⟨z,g,hg⟩ := C.cone (𝟙 a)
  have hz : C.ext a b z := ⟨e.hom,e.inv ≫ g,
    C.of_iso' (.refl _) e (.refl _) hg (by simp) (by simp)⟩
  exact (h ⟨_,_,hg⟩).trans (h hz).symm

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] [HasCoeff K] {n : ℕ} {π : UCusp F n}

theorem Charge.triple (h : Charge.{u} K) (hn : 2 ≤ n) (hc : π.Centered)
    (t : Triple.{u} (ZF K ι) n)
    (ht : t.Equations motionWeight (motionPlacements K ι) π.satake) :
    ChargeAt K ι π t.move t.y := by
  obtain ⟨x,hx⟩ := ht.nonzero
  exact h ι hn π hc _ _ (fun e ↦ hx (congr_fun e x))
    (fun _ ↦ iso ht.charge (ht.move_one _))
    (fun _ _ _ ↦ iso ht.charge (ht.move_mul ..)) ht.interp

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
