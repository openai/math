module

public import OAI.NumberTheory.Langlands.ParamBasic
import OAI.NumberTheory.Langlands.Representative
import OAI.NumberTheory.Langlands.Param.Semisimple
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Additive operations are linear in characters
-/

public section

lemma OAI.NumberTheory.Langlands.LinearIndependent.exists_through {k V W ι : Type*} [Field k]
    [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    {f : ι → V} (h : LinearIndependent k f) (g : ι → W) :
    ∃ L : V →ₗ[k] W, ∀ i, L (f i) = g i := by
  obtain ⟨L, hL⟩ := ((Finsupp.linearCombination k g).comp h.repr).exists_extend
  refine ⟨L, fun i => ?_⟩
  let x : Submodule.span k (Set.range f) := ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩
  simpa [h.repr_eq_single i x rfl] using DFunLike.congr_fun hL x

namespace OAI.NumberTheory.Langlands.Param

open Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

lemma linearIndependent_char {ι : Type*} (P : ι → Param G) (h : ∀ i, (P i).Simple)
    (hi : Function.Injective P) :
    LinearIndependent ℂ (fun i => (P i).char) := by
  simpa only [char_rep] using FRep.linearIndependent_char (fun i => (P i).rep) h
    (fun _ _ hn e => hn (hi ((iso_rep_iff ..).mp e)))

/-- An additive operation on parameters valued in a complex vector space
is linear in the character. -/
theorem exists_linear_char {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Param G → V) (h : ∀ P Q, f (P + Q) = f P + f Q) :
    ∃ L : (G → ℂ) →ₗ[ℂ] V, ∀ P : Param G, L P.char = f P := by
  obtain ⟨L, hL⟩ := (linearIndependent_char (P := fun i : {p : Param G // p.Simple} => i.val)
    Subtype.property Subtype.val_injective).exists_through (fun i => f i.val)
  refine ⟨L, fun P => ?_⟩
  induction P using simple_induction with
  | zero =>
    have h0 : f 0 = 0 := by simpa using (h 0 0).symm
    rw [char_zero, map_zero, h0]
  | simple Q hq => exact hL ⟨Q, hq⟩
  | add A B ih ih' => rw [char_add, map_add, ih, ih', h]

end OAI.NumberTheory.Langlands.Param
