module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Associate
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Quotient sheaves -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.VSub
open FundamentalCurve.Sites CategoryTheory

variable {k : Type} [CommRing k] {X : Display k} {F : VP X}

/-- Largest subpresheaf contained in given subspaces. -/
def interior (P : ∀ Y, Submodule ℝ (VAt F Y)) : VSub F where
  on Y :=
    { carrier := {x | ∀ ⦃Z⦄ (f : Z ⟶ Y), resm F f x ∈ P Z}
      zero_mem' := fun Z f => by rw [map_zero]; exact (P Z).zero_mem
      add_mem' := fun hx hy Z f => by rw [map_add]; exact (P Z).add_mem (hx f) (hy f)
      smul_mem' := fun c _ hx Z f => by rw [map_smul]; exact (P Z).smul_mem c (hx f) }
  res _ _ f _ hx _ g := by rw [← resm_comp_apply]; exact hx _

lemma interior_le (P : ∀ Y, Submodule ℝ (VAt F Y)) (Y) :
    (interior P).on Y ≤ P Y :=
  fun _ hx => by simpa only [resm_id, LinearMap.id_apply] using hx (𝟙 _)

variable (S : VSub F)

/-- Quotient presheaf. -/
abbrev quotient : VP X where
  obj Y := ModuleCat.of ℝ (VAt F Y.unop ⧸ S.on _)
  map f := ModuleCat.ofHom ((S.on _).mapQ _ (resm F f.unop) (fun _ => S.res _))
  map_id _ := ModuleCat.hom_ext <| by
    rw [unop_id]
    simp only [ModuleCat.hom_ofHom, ModuleCat.hom_id, resm_id]
    exact Submodule.mapQ_id ..
  map_comp _ _ := ModuleCat.hom_ext <| by
    simp only [unop_comp, ModuleCat.hom_ofHom, ModuleCat.hom_comp, resm_comp]
    exact Submodule.mapQ_comp ..

/-- Quotient sheaf. -/
def q : VP X := (associate S.quotient).dst

theorem q_sheaf : Presheaf.IsSheaf X.J S.q :=
  (associate S.quotient).sheaf

/-- Quotient map. -/
def π (Y) : VAt F Y →ₗ[ℝ] VAt S.q Y :=
  ((associate S.quotient).rep Y).comp (S.on Y).mkQ

variable {Y Z : X.Test}

lemma res_π (f : Z ⟶ Y) (x) :
    resm S.q f (S.π Y x) = S.π Z (resm F f x) :=
  (associate S.quotient).res ..

lemma π_eq {x y} :
    S.π Y x = S.π Y y ↔ x - y ∈ S.close.on Y := by
  refine (associate S.quotient).eq_iff.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact h.mono fun _ _ h => by rw [map_sub]; exact Submodule.Quotient.eq _ |>.mp h
  · exact (S.mem_close.mp h).mono fun _ _ h => Submodule.Quotient.eq _ |>.mpr
      (by rwa [← map_sub])

lemma π_zero {x} : S.π Y x = 0 ↔ x ∈ S.close.on Y := by rw [← map_zero (S.π Y), π_eq, sub_zero]

lemma locally_π (x : VAt S.q Y) :
    Locally Y fun Z f => ∃ y, S.π Z y = resm S.q f x := by
  refine ((associate S.quotient).loc x).mono ?_
  rintro Z f ⟨z,h⟩
  obtain ⟨y,rfl⟩ := (S.on Z).mkQ_surjective z
  exact ⟨y,h⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.VSub
