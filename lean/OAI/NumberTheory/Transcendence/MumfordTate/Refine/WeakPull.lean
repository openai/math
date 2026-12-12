module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.PeelCoh

/-!
# Weak pullbacks

Cells don't need actual categorical pullbacks: one uses a shifted cone,
with a simple cohomological universal property up to adding an
extraneous summand. Given f : A → D, g : B → D we find R mapping
to both, with

    H(D) → H(A) × H(B) → H(R)

exact in the middle for **any** cohomology. In particular H(B) → H(R)
is injective if H(D) → H(A) is. Used in comparing two presentations of
a de Rham class.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Transcendence.Cell

universe u
variable {C : Type*} [Category* C] {A B D : Cell C}

lemma exists_split_pair (A B : Cell C) :
    ∃ (R : Cell C) (i : A ⟶ R) (j : B ⟶ R) (p : R ⟶ A) (q : R ⟶ B),
      i ≫ p = 𝟙 _ ∧ j ≫ q = 𝟙 _ ∧ j ≫ p = 0 ∧ i ≫ q = 0 := by
  let e := A.shiftCancelIso
  let f : A.shift (-1) ⟶ B := 0
  refine ⟨cone f, coneLift f e.inv (by simp [f]), inCone f, πCone f ≫ e.hom,
    coneDesc f (𝟙 _) (by simp [f]), by simp, by simp, by simp, ?_⟩
  ext
  simp [comp_f, Fintype.sum_sum_type]

lemma exists_weak_kernel (f : A ⟶ B) :
    ∃ (R : Cell C) (r : R ⟶ A), ∀ (P : Cᵒᵖ ⥤ Cx.{u}) (n : ℤ),
      Function.Exact ((pull P f).H n) ((pull P r).H n) := by
  refine ⟨_, πCone (shiftMap f (-1)) ≫ A.shiftCancelIso.hom, ?_⟩
  intro P n x
  have h : -1 + n = n-1 := by omega
  rw [pull_comp, Cx.comp_H, AddMonoidHom.comp_apply, ← neg_eq_zero,
    ← coneδ_HShift _ _ (sub_add_cancel n 1), (coneLES ..).right, Set.mem_range, Set.mem_range]
  refine (exists_congr (fun y ↦ ?_)).trans ((B.HShift P h).surjective.exists.symm)
  rw [← (A.HShift P h).injective.eq_iff, HShift_cancel _ _ (sub_add_cancel n 1),
      HShift_naturality]

lemma exists_weak_pull (f : A ⟶ D) (g : B ⟶ D) :
    ∃ (R : Cell C) (a : R ⟶ A) (b : R ⟶ B), ∀ (P : Cᵒᵖ ⥤ Cx.{u}) (n : ℤ),
      ∀ x y, (pull P a).H n x = (pull P b).H n y ↔
        ∃ z, (pull P f).H n z = x ∧ (pull P g).H n z = y := by
  obtain ⟨M,i,j,p,q,ip,jq,jp,iq⟩ := exists_split_pair A B
  obtain ⟨R,r,h⟩ := exists_weak_kernel.{u} (p ≫ f - q ≫ g)
  refine ⟨R,r ≫ p,r ≫ q,?_⟩
  intro P n x y
  have act {A B D : Cell C} (f : A ⟶ B) (g : B ⟶ D) z :
      (pull P (f ≫ g)).H n z = (pull P f).H n ((pull P g).H n z) := by simp
  rw [act, act, ← sub_eq_zero, ← map_sub, h P n, Set.mem_range]
  refine exists_congr fun z ↦ ?_
  rw [pull_sub, Cx.sub_H, AddMonoidHom.sub_apply, act, act]
  refine ⟨fun e ↦ ⟨?_,?_⟩, ?_⟩
  · have e' := congrArg ((pull P i).H n) e
    simp only [map_sub, ← act i p, ← act i q, ip, iq] at e'
    simpa using e'
  · have e' := congrArg ((pull P j).H n) e
    simp only [map_sub, ← act j p, ← act j q, jp, jq] at e'
    simpa using e'
  · rintro ⟨rfl,rfl⟩; rfl

lemma exists_cover_pull (P : Cᵒᵖ ⥤ Cx) (n : ℤ)
    (f : A ⟶ D) (g : B ⟶ D) (hf : Function.Injective ((pull P f).H n)) :
    ∃ (R : Cell C) (a : R ⟶ A) (b : R ⟶ B),
      Function.Injective ((pull P b).H n) ∧
        (pull P (a ≫ f)).H n = (pull P (b ≫ g)).H n := by
  obtain ⟨R,a,b,h⟩ := exists_weak_pull f g
  refine ⟨R,a,b, (injective_iff_map_eq_zero _).mpr ?_, ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (h P n 0 y).mp ((map_zero _).trans hy.symm)
    obtain rfl : z = 0 := hf (hz.trans (map_zero _).symm)
    exact map_zero _
  · rw [pull_comp, pull_comp, Cx.comp_H, Cx.comp_H]
    exact AddMonoidHom.ext (fun z ↦ (h P n _ _).mpr ⟨z,rfl,rfl⟩)

end OAI.NumberTheory.Transcendence.Cell
