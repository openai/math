module

public import OAI.NumberTheory.Langlands.GM.Shape.Word

/-!
# Operations on matrix coefficients.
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

variable {Ω : Type} (g : Ω → (Matrix ι ι ℂ)ˣ)

def IsCoeff (f : Ω → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape ι J) (u v : J → ℂ),
    ∀ x, f x = u ⬝ᵥ (s.act (g x) *ᵥ v)

lemma Shape.plus_vec (s : Shape ι J) (t : Shape ι J') (a : Aˣ) (u : J → ℂ) (u' : J' → ℂ) :
    (s.plus t).act a *ᵥ Sum.elim u u' =
      Sum.elim (s.act a *ᵥ u) (t.act a *ᵥ u') := by
  simp [act, fromBlocks_mulVec]

def outerV (u : J → ℂ) (u' : J' → ℂ) (p : J × J') : ℂ := u p.1 * u' p.2

omit [DecidableEq J] [DecidableEq J'] in
lemma outerV_dot (u v : J → ℂ) (u' v' : J' → ℂ) :
    outerV u u' ⬝ᵥ outerV v v' = (u ⬝ᵥ v) * (u' ⬝ᵥ v') := by
  simp only [dotProduct, outerV, Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_mul_mul_comm ..


lemma Shape.tens_vec (s : Shape ι J) (t : Shape ι J') (a : Aˣ) (u : J → ℂ) (u' : J' → ℂ) :
    (s.tens t).act a *ᵥ outerV u u' =
      outerV (s.act a *ᵥ u) (t.act a *ᵥ u') := by
  funext ⟨i,j⟩
  exact outerV_dot (s.act a i) u (t.act a j) u'

namespace IsCoeff

lemma const (c : ℂ) : IsCoeff g (fun _ => c) := by
  refine ⟨_,_,_, .trivial, fun _ => c, fun _ => 1, ?_⟩
  simp [Shape.act, dotProduct]

lemma entry (s : Shape ι J) (i j) : IsCoeff g (fun x => s.act (g x) i j) :=
  ⟨_,_,_,s, Pi.single i 1, Pi.single j 1, by simp⟩

variable {g} {f f' : Ω → ℂ}

lemma add (h : IsCoeff g f) (k : IsCoeff g f') : IsCoeff g (f + f') := by
  obtain ⟨_,_,_,s,u,v,h⟩ := h
  obtain ⟨_,_,_,t,u',v',k⟩ := k
  refine ⟨_,_,_, s.plus t, Sum.elim u u', Sum.elim v v', ?_⟩
  intro x
  rw [Pi.add_apply,h,k,s.plus_vec]
  simp [dotProduct, Fintype.sum_sum_type]

lemma mul (h : IsCoeff g f) (k : IsCoeff g f') : IsCoeff g (f * f') := by
  obtain ⟨_,_,_,s,u,v,h⟩ := h
  obtain ⟨_,_,_,t,u',v',k⟩ := k
  refine ⟨_,_,_, s.tens t, outerV u u', outerV v v', ?_⟩
  intro x
  rw [Pi.mul_apply,h,k,s.tens_vec,outerV_dot]
