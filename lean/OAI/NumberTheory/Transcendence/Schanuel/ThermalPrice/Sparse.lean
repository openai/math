module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Archimedean

/-!
## Sparse support relabeling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open TensorHeight TensorPrice
open scoped Kronecker BigOperators

variable {K : Subfield ℂ}
variable {I X Y Z : Type} {LX : Layout Plane X} {LY : Layout Plane Y}

namespace LocalPrice
variable {v : Profile} {c : LocalIndex K} {t w : ℝ}
variable {s : Finset Plane} {u : ℝ}

variable {σ : K →+* ℂ} (P : LocalPrice v (some σ) t)

lemma extend_local [Nonempty Y] {p : I → X} {q : I → Y}
    (h : ∀ i j a, LX.rel a (p i) (p j) → LY.rel a (q i) (q j)) :
    ∃ f, LX.Local LY f ∧ ∀ i, f (p i) = q i := by
  have ft (a) : Function.FactorsThrough (LY.coord a ∘ q) (LX.coord a ∘ p) :=
    fun i j e => LY.at_coord _ _ _ (h i j a ((LX.coord_eq_iff ..).mp e))
  choose g hg using fun a => (Function.factorsThrough_iff _).mp (ft a)
  let f x := LY.legEquiv.symm fun a => g a (LX.coord a x)
  have e x a : LY.coord a (f x) = g a (LX.coord a x) :=
    congrFun (LY.legEquiv.apply_symm_apply _) a
  refine ⟨f, fun a x y hr => ?_, fun i => LY.separate fun a => ?_⟩
  · rw [← LY.coord_eq_iff,e,e, LX.at_coord _ _ _ hr]
  · rw [← LY.coord_eq_iff,e]
    exact congrFun (hg a).symm i

lemma sparse [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {x : X → K} {y : Y → K}
    (p : I → X) (q : I → Y)
    (hl : ∀ i j a, LX.rel a (p i) (p j) ↔ LY.rel a (q i) (q j))
    (he : ∀ i, x (p i) = y (q i))
    (hx : ∀ j, x j ≠ 0 → j ∈ Set.range p)
    (hy : ∀ j, y j ≠ 0 → j ∈ Set.range q) :
    P.ρ LX x = P.ρ LY y := by
  obtain ⟨f,lf,ef⟩ := extend_local (fun i j a => (hl i j a).mp)
  obtain ⟨g,lg,eg⟩ := extend_local (fun i j a => (hl i j a).mpr)
  let z (j : X × Y) := if ∃ i, (p i, q i) = j then x j.1 else 0
  have ex : x = z ∘ (fun j => (j,f j)) := by
    funext j
    dsimp [z]
    split
    · rfl
    · rename_i n
      by_contra h
      obtain ⟨i,rfl⟩ := hx j h
      exact n ⟨i,by rw [ef]⟩
  have ey : y = z ∘ (fun j => (g j,j)) := by
    funext j
    dsimp [z]
    split
    · rename_i h
      obtain ⟨i,h⟩ := h
      obtain rfl : q i = j := congrArg Prod.snd h
      rw [eg,he]
    · rename_i n
      by_contra h
      obtain ⟨i,rfl⟩ := hy j h
      exact n ⟨i,by rw [eg]⟩
  rw [ex,ey]
  trans P.ρ (LX.prod LY) z
  · refine P.embed (LX.local_id.prod lf) (fun _ _ e => congrArg Prod.fst e) z
      (fun j n => ite_eq_right ?_)
    rintro ⟨i,rfl⟩
    exact n ⟨p i,Prod.ext rfl (ef _)⟩
  · symm
    refine P.embed (lg.prod LY.local_id) (fun _ _ e => congrArg Prod.snd e) z
      (fun j n => ite_eq_right ?_)
    rintro ⟨i,rfl⟩
    exact n ⟨q i,Prod.ext (eg _) rfl⟩

end LocalPrice
end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
