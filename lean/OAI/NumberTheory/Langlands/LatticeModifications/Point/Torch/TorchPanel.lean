module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Panel
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Capsid

/-!
# Selecting panels for torches

Common mask region; additionally a layer property asserted by one antenna.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}

namespace Torch

variable (T : Torch S D m) (s : ℝ)

/-- Common geometric condition. -/
structure Netting (M : Set (Offset S.n F)) (N : T.Panel f) : Prop where
  sub : N.In M
  loss : N.loss = T.loss s
  mesh : ∀ x ∈ M, ∃ k, T.Cheap s k ∧ ∃ g ∈ N.tiles k,
    T.Aux s k ∨ g⁻¹ * x ∈ S.chart.cube (cinderMesh s 0)

/-- Layer property on any large bank. -/
def Layered (L : Finset (Offset S.n F) → Prop) (N : T.Panel f) : Prop :=
  ∀ k, (N.tiles k).card ≤ 1 ∨ T.Main s k ∧ L (N.tiles k)

lemma panels (hf : D.f ⊆ f) (M : Set (Offset S.n F))
    (L : Finset (Offset S.n F) → Prop)
    (Z : Fin (cinderCount S s) → Finset (Offset S.n F))
    (hZ : ∀ j, (Z j : Set (Offset S.n F)) ⊆ M ∧ L (Z j))
    (mesh : ∀ x ∈ M, ∃ j, ∃ g ∈ Z j, g⁻¹ * x ∈ S.chart.cube (cinderMesh s 0)) :
    ∃ N : T.Panel f, T.Sealed s B t → T.Netting s M N ∧ T.Layered s L N := by
  by_cases hT : T.Sealed s B t
  swap
  · exact ⟨⟨hf,fun _ => ∅,T.loss s⟩, fun h => absurd h hT⟩
  rcases hT.fire with ⟨k,hk⟩ | ⟨e,he⟩
  · rcases M.eq_empty_or_nonempty with rfl|⟨g,hg⟩
    · refine ⟨⟨hf,fun _ => ∅,T.loss s⟩,
        fun _ => ⟨⟨?_,rfl,by simp⟩,?_⟩⟩ <;> simp [Layered,Projector.Panel.In]
    · refine ⟨⟨hf,fun _ => {g},T.loss s⟩,
        fun _ => ⟨⟨?_,rfl,fun _ _ => ⟨k,hk.1,_,Finset.mem_singleton_self _,Or.inl hk⟩⟩,?_⟩⟩
      · simp [Projector.Panel.In,hg]
      · simp [Layered]
  · let tiles := Function.extend e Z (fun _ => ∅)
    let N : T.Panel f := ⟨hf,tiles,T.loss s⟩
    have yes j : N.tiles (e j) = Z j := e.injective.extend_apply Z (fun _ => ∅) j
    have no k (hk : k ∉ Set.range e) : N.tiles k = ∅ := Function.extend_apply' Z (fun _ => ∅) k hk
    refine ⟨N,fun _ => ⟨⟨?_,rfl,?_⟩,?_⟩⟩
    · intro k
      by_cases h : k ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h
        rw [yes]
        exact (hZ j).1
      · simp [no k h]
    · intro x hx
      obtain ⟨j,g,hg,near⟩ := mesh x hx
      exact ⟨_,(he j).1,g,by rwa [yes],.inr near⟩
    · intro k
      by_cases h : k ∈ Set.range e
      · obtain ⟨j,rfl⟩ := h
        rw [yes]
        exact .inr ⟨he j,(hZ j).2⟩
      · simp [no k h]

end Torch
end OAI.NumberTheory.Langlands.LatticeModifications.Point
