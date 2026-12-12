module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Defs

/-!
# Main inputs to the EDS completeness argument

Besides numerical independence results (see assembly).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS

open Curves

/-- Analytic side (includes setup). -/
structure SoundAt (K : Type) [Field K] [Algebra K ℂ] : Prop where
  polynomiality : ∃ e : Polynomial (H0 K) ≃ₐ[K] H1 K, e Polynomial.X = y K ∧
      ∀ v, e (Polynomial.C v) = forget K v
  regularization : ∃! reg : H1 K →ₐ[K] H0 K, IsReg reg
  evaluation : ∃! z : H0 K →ₐ[K] ℂ, Evaluates z
  eds : ∀ reg : H1 K →ₐ[K] H0 K, IsReg reg →
    ∀ z : H0 K →ₐ[K] ℂ, Evaluates z → ∀ u v, z (rel reg u v) = 0

def Sound : Prop := ∀ (K : Type) [Field K] [Algebra K ℂ], SoundAt K

/-! ## Algebraic side (upper bound) -/

/-- Words indexing sufficient generators. Like the indices of the
Hoffman family but coded by letter substitutions
`3 (false) ↦ xyy`, `2 (true) ↦ xy`. -/
def coded : List Bool → Index
  | [] => unitIndex
  | false :: w => ⟨1 :: 0 :: (coded w).val, by simp⟩
  | true :: w => ⟨1 :: (coded w).val, by simp⟩

lemma spell_coded (w : List Bool) :
    spell (coded w).val =
      w.flatMap (fun b => if b then [false,true] else [false,true,true]) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [coded, ih]

lemma length_spell_coded (w : List Bool) :
    (spell (coded w).val).length = Hoffman.weight w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [coded, ih, Hoffman.weight, Hoffman.digits, Hoffman.digit] <;> omega

def Generation : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
  ∀ reg : H1 K →ₐ[K] H0 K, IsReg reg →
  ∀ n (B : Subalgebra K (H0 K)),
    (∀ u v, rel reg u v ∈ B) →
    (∀ w, Hoffman.Lyndon w → Hoffman.weight w ≤ n → Z K (coded w) ∈ B) →
    (∀ i : Index, (spell i.val).length ≤ n → Z K i ∈ B)

end OAI.NumberTheory.Transcendence.MixedTate.EDS
