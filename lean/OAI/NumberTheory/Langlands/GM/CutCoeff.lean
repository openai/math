module

public import OAI.NumberTheory.Langlands.GM.Coeff
public import OAI.NumberTheory.Langlands.GM.Cuts
public import OAI.NumberTheory.Langlands.GM.Shape.WordSpace
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Invariant tensors detect equations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

variable {G : Subgroup ((Matrix ι ι ℂ)ˣ)}
namespace Shape

def locks (s : Shape ι J) (G : Subgroup (Aˣ)) : Set (Aˣ) :=
  {g | ∀ v, s.Fixed G v → s.act g *ᵥ v = v}

lemma plus_locks (s : Shape ι J) (t : Shape ι J') :
    (s.plus t).locks G ⊆ s.locks G ∩ t.locks G := by
  intro g h
  constructor
  · intro v hv
    have e := h (Sum.elim v 0) (fun x hx => by rw [plus_vec, hv x hx, mulVec_zero])
    rw [plus_vec] at e
    exact funext fun i => congrFun e (.inl i)
  · intro v hv
    have e := h (Sum.elim 0 v) (fun x hx => by rw [plus_vec, hv x hx, mulVec_zero])
    rw [plus_vec] at e
    exact funext fun i => congrFun e (.inr i)

lemma locks_end (s : Shape ι J) {g : Aˣ} (hg : g ∈ (s.dual.tens s).locks G)
    {P : B} (h : ∀ x ∈ G, Commute (s.act x) P) :
    Commute (s.act g) P := by
  have he := hg P.vec (fun x hx => by
    rw [act, act, kronecker_mulVec_vec, transpose_transpose, (h x hx).eq,
        mul_assoc, act_mul_inv, mul_one])
  rw [act, act, kronecker_mulVec_vec, transpose_transpose, vec_inj] at he
  exact calc
    _ = s.act g * P * s.act g⁻¹ * s.act g := by rw [mul_assoc, act_inv_mul, mul_one]
    _ = _ := by rw [he]


lemma locks_mem (s : Shape ι J) (hs : ∀ x ∈ G, star x ∈ G)
    {U} (hU : s.Stable G U) {g} (hg : g ∈ (s.dual.tens s).locks G)
    {v} (hv : v ∈ U) : s.act g *ᵥ v ∈ U := by
  have hc := s.locks_end hg (fun _ hx => hU.comm hs hx)
  rw [← ortProj_fix U hv, mulVec_mulVec, hc.eq, ← mulVec_mulVec]
  exact ortProj_mem ..

end Shape

lemma locks_detect (hs : ∀ x ∈ G, star x ∈ G) {f : Aˣ → ℂ}
    (hf : IsCoeff id f) (hz : ∀ x ∈ G, f x = 0) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape ι J),
      ∀ g ∈ s.locks G, f g = 0 := by
  obtain ⟨K,_,_,t,u,v,h⟩ := hf
  refine ⟨_,_,_, t.dual.tens t, ?_⟩
  have hv : v ∈ t.span G {v} := t.mem_span _ rfl
  have hspan (w) (hw : w ∈ t.span G {v}) : u ⬝ᵥ w = 0 := by
    unfold Shape.span at hw
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨g,hg,_,rfl,rfl⟩ := hx
      exact (h g).symm.trans (hz g hg)
    | zero => simp
    | add _ _ _ _ a b => rw [dotProduct_add,a,b,add_zero]
    | smul _ _ _ a => rw [dotProduct_smul,a,smul_zero]
  intro g hg
  exact (h g).trans (hspan _ (t.locks_mem hs (t.stable_span G _) hg hv))

lemma locks_detect_finite (hs : ∀ x ∈ G, star x ∈ G) (S : Finset (Aˣ → ℂ))
    (hf : ∀ f ∈ S, IsCoeff id f ∧ ∀ x ∈ G, f x = 0) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape ι J),
      ∀ g ∈ s.locks G, ∀ f ∈ S, f g = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,_,_,.trivial, by simp⟩
  | @insert f S _ ih =>
    have hh := hf f (Finset.mem_insert_self ..)
    obtain ⟨_,_,_,s,h⟩ := locks_detect hs hh.1 hh.2
    obtain ⟨_,_,_,t,k⟩ := ih (fun _ hg => hf _ (Finset.mem_insert_of_mem hg))
    refine ⟨_,_,_,s.plus t, ?_⟩
    intro g hg F hF
    have p := s.plus_locks t hg
    rcases Finset.mem_insert.mp hF with rfl|hm
    · exact h g p.1
    · exact k g p.2 F hm
