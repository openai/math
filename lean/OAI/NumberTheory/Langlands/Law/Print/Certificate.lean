module

public import OAI.NumberTheory.Langlands.Law.Print.Track
import Mathlib.Tactic.LinearCombination

/-!
# Compensation by dummy letters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law.Print

open scoped Ac


open Ink Plate

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  {p : Bench K → Prop} {P Q R : Bench K} {X : P.H}
  {ι κ : Type} [Fintype ι] [Fintype κ]

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
variable {j : TFun A K} (hj : j.toAF.Scales 1)
variable {Y : A} {a : Option ι → Mor (j Y) (j Y)} {t : κ} {z : Letters (Dots ι κ) X} {r δ : ℝ}

def bare (y r : ℝ) : Bool → ℝ
  | false => y - r
  | true => r

def thick (y r : ℝ) : Bool → ℝ
  | false => 2 * y - r
  | true => r + 2 * y

abbrev body (z : Letters (Dots ι κ) X) : Letters ι X :=
  fun i => z (.inl i)

structure Cert (p : Bench K → Prop) (a : Option ι → Mor (j Y) (j Y)) (t : κ)
    (z : Letters (Dots ι κ) X) (r δ : ℝ) : Prop where
  rank : score true a (body z) ⊤ = len P.H X * r
  tracked (v : Bool) : Tracks v a (body z) p (bare (len A Y) r v) δ (z (.inr (t,v)))

omit [Fintype κ] in
theorem Cert.act (h : Cert p a t z r δ) (b : BExt P Q) :
    Cert p a t (b.act z) r δ where
  rank := (act_top true a (body z) b).trans (h.rank.trans (by rw [b.len_eq]))
  tracked v := (h.tracked v).act b

include hj

theorem Cert.bounds (h : Cert p a t z r δ) (hp : p P) (v : Bool) (V : Sb X) :
    score v (plate j a t) z V ≤ rk V * thick (len A Y) r v + δ := by
  obtain ⟨k,i⟩ := Plate.bounds P.S j a t z P.meas V
  have e := h.tracked v P hp (.id P) V
  rw [hj.len_eq] at k i e
  change score v a (body z) V ≤ _ * rk V + _ * (rk V - rk (V ⊓ (z _).pull V)) + _ at e
  cases v
  · refine k.trans (le_trans (add_le_add e le_rfl) ?_)
    change (_ - _) * _ + _ * (_ - rk (V ⊓ (z _).pull V)) + _ + _ ≤ _
    unfold thick; apply le_of_eq; ring
  · refine i.trans (le_trans (add_le_add e le_rfl) ?_)
    change r * _ + _ * (_ - rk (V ⊓ (z _).pull V)) + _ + _ ≤ _
    unfold thick; apply le_of_eq; ring

variable {x : Letters ι X}

theorem bare_top (hr : score true a x ⊤ = len P.H X * r) (v : Bool) :
    score v a x ⊤ = bare (len A Y) r v * len P.H X := by
  cases v
  · rw [score_image] at hr
    rw [score_top, bare, sub_mul, mul_comm _ (len P.H X), mul_comm r,
      ← hr, ← hj.len_eq Y, ← P.meas.len_mul]
    exact eq_sub_of_add_eq ((len P.H).ker_add_rk _)
  · rw [hr, bare, mul_comm]

end OAI.NumberTheory.Langlands.Law.Print
