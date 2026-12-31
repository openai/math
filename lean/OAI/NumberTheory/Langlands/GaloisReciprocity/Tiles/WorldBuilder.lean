module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# World construction

The mission's supply, with the threshold from the band theorem,
gives worlds with various capabilities. Independent of the clock.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands
open Logic.Langlands.Pulse Real Filter

variable [Scope]

lemma often_huge {f : ℝ → Prop} (h : ∀ᶠ x in atTop, f x)
    {x : ∀ [Tick], ℝ} (g : Huge (glim x)) : Often (f x) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp h
  pulse [(limited_std B).lt g] with t
  exact hB x t.le

namespace Mission.Supply
variable {M : Mission}

private def Knob (M : Mission) (t : ℝ) : Prop :=
  ∀ (L : Stage M) (P), L.Available t P → L.toMill.Works

omit [Scope] in
private lemma knob (M : Mission) (laws : Band.Theorem) : ∃ t, Knob M t := by
  obtain ⟨t,f⟩ := laws M.pnt
  refine ⟨t,fun L P a => ⟨a.sound,a.sampling,?_⟩⟩
  rw [a.eq]
  exact f _ _ a.prime a.sound

private lemma build (sup : M.Supply) {t : ℝ} (ht : Knob M t)
    {P : ∀ [Tick], ℝ} {goal : ∀ [Tick], Stage M → Prop}
    (h : Often (∃ L : Stage M, L.Available t P ∧ goal L)) :
    ∃ L : ∀ [Tick], Stage M, World L P ∧ Often (goal L) := by
  have : Nonempty (Stage M) := by
    obtain ⟨_,L,_⟩ := h.exists_tick
    exact ⟨L⟩
  obtain ⟨L,a⟩ := Often.choose h
  refine ⟨L, ⟨sup.good,?_,?_,?_⟩,?_⟩
  · pulse [a] with f; exact f.1.toValid
  · pulse [a] with f; exact ht _ _ f.1
  · have : glim L.threshold = uf.std t := by pulse [a] with f; exact f.1.eq
    rw [this]; exact limited_std _
  · pulse [a] with f; exact f.2

theorem build_mesh (sup : M.Supply) (laws : Band.Theorem)
    {P : ∀ [Tick], ℝ} (hp : 1 ≤ glim P) :
    ∃ L : ∀ [Tick], Stage M, World L P ∧ Often (L.Mesh P) := by
  obtain ⟨t,ht⟩ := knob M laws
  apply build sup ht (goal := fun L => L.Mesh P)
  pulse [hp] with g
  exact sup.mesh t _ g

theorem build_deep (sup : M.Supply) (laws : Band.Theorem)
    {T : ∀ [Tick], ℝ} (hp : Huge (glim T)) :
    ∃ (k : ℕ) (_ : 0 < k) (L : ∀ [Tick], Stage M),
      World L (exp (3*T)) ∧ Often (L.DeepKit k T) := by
  obtain ⟨t,ht⟩ := knob M laws
  obtain ⟨k,hk,f⟩ := sup.deep t
  exact ⟨k,hk,build sup ht (goal := fun L => L.DeepKit k T) (often_huge f hp)⟩

theorem build_pack (sup : M.Supply) (laws : Band.Theorem)
    {T : ∀ [Tick], ℝ} (hp : Huge (glim T)) :
    ∃ (k : ℕ) (_ : 0 < k) (L : ∀ [Tick], Stage M),
      World L (exp (3*T)) ∧ Often (L.Mesh (exp (3*T)) ∧ L.PackKit k T) := by
  obtain ⟨t,ht⟩ := knob M laws
  obtain ⟨k,hk,f⟩ := sup.pack t
  exact ⟨k,hk,build sup ht
    (goal := fun L => L.Mesh (exp (3*T)) ∧ L.PackKit k T) (often_huge f hp)⟩

end Mission.Supply
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
