module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Basic.Complex.Basic

import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-! Detection of slots by insertion equation. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Module
open scoped MonoidAlgebra

variable {G : Type*} [Group G] {X : FRep ℂ G}
  {ι : Type*} [Fintype ι] {Y : ι → FRep ℂ G}

/-- The equation forces every slot to be of type X. -/
theorem insert_iso (hx : X.Simple) (hy : ∀ i, (Y i).Simple)
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ins : ∀ i, End ℂ (Y i) →ₐ[ℂ] End ℂ W) (w : W) (hw : w ≠ 0)
    (h : ∀ g, ∑ i, ins i ((Y i).ρ g) w = X.char g • w) (i) :
    (Y i).Iso X := by
  classical
  let A : Option ι → FRep ℂ G
    | none => X
    | some j => Y j
  have s : ∀ j, (A j).Simple
    | none => hx
    | some j => hy j
  let p j : End ℂ (A j) := if (A j).Iso X then 0 else 1
  have hp j k (f : (A j).Hom (A k)) (x) : f (p j x) = p k (f x) := by
    by_cases hf : f = 0
    · simp [hf]
    have e := (s j).iso (s k) hf
    have eq : (A j).Iso X ↔ (A k).Iso X := ⟨e.symm.trans, e.trans⟩
    by_cases he : (A k).Iso X <;> simp [p, eq, he]
  obtain ⟨a, ha⟩ := FRep.simultaneous_density A (fun j ↦ (s j).semisimple) p hp
  have alg (b : ℂ[G]) : ∑ j, ins j ((Y j).ρ.asAlgebraHom b) w =
      LinearMap.trace ℂ X (X.ρ.asAlgebraHom b) • w := by
    induction b using MonoidAlgebra.induction_on with
    | of g => simp only [Representation.asAlgebraHom_of]; exact h g
    | add _ _ h h' =>
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib,h,h',add_smul]
    | smul _ _ h =>
      simp only [map_smul, LinearMap.smul_apply, ← Finset.smul_sum,h,smul_assoc]
  have x : X.ρ.asAlgebraHom a = 0 := by simpa [p,A] using ha none
  have y j : ins j ((Y j).ρ.asAlgebraHom a) w = if ¬(Y j).Iso X then w else 0 := by
    rw [show (Y j).ρ.asAlgebraHom a = if (Y j).Iso X then 0 else 1 from ha (some j)]
    by_cases he : (Y j).Iso X <;> simp [he]
  let t := Finset.univ.filter (fun j ↦ ¬(Y j).Iso X)
  have eq := alg a
  simp_rw [x,map_zero,zero_smul,y,← Finset.sum_filter, Finset.sum_const] at eq
  change t.card • w = 0 at eq
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero] at eq
  have ht : t.card = 0 := by exact_mod_cast eq.resolve_right hw
  by_contra ne
  exact (Finset.card_pos.mpr (show t.Nonempty from ⟨i,by simp [t,ne]⟩)).ne' ht

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
