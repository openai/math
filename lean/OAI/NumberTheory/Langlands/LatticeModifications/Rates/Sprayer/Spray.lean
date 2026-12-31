module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
public import Mathlib.Analysis.Matrix.Normed
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sprayer.SprayTriangle

/-!
# Spraying packet messages

Paper 4, `rates:coarse`, “Shears”. Joint shear on a packet, by simultaneous
permutations rather than by multiplying elementary matrices.
The permutation depends only on the intended physical maps (`Pattern`),
so can be made before specializing frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates


open Matrix Real
open Compression (V)
open scoped Matrix.Norms.Operator BigOperators

/-- A packet with coarse messages ready to shear. -/
structure Sprayer (ρ ι : Type) where
  t : Tuner
  s : ℝ
  level : ρ → ℕ

namespace Sprayer

variable {ρ ι : Type} (S : Sprayer ρ ι)

/-- A block-lower-unitriangular shear specified by the part strictly under diagonal. -/
structure Pattern where
  F : ρ → ρ → Matrix ι ι ℝ
  lower {i j} (h : F i j ≠ 0) : S.level j < S.level i

variable [Fintype ι]

abbrev label := Ink.label S.t ι S.s
abbrev C := (S.t.width ι).C

variable (i : ρ)

abbrev width := Ink.width S.s (S.level i)

abbrev blur := Ink.blur S.s (S.level i)

/-- Message vector. -/
def msg (x : S.label) : V ι := ((Ink.msg S.t ι S.s (S.level i)).m x).1

/-- Message vectors across a packet. -/
def points (x : ρ → S.label) : ρ → V ι := fun i => S.msg i (x i)

local instance finiteLabel (M : Lab finiteKit) : Fintype M := Fintype.ofFinite _

def JetGood (z : V ι) (e : Equiv.Perm S.label) : Prop :=
  (𝔼 x, min 1 (‖S.msg i x + z - S.msg i (e x)‖ / S.blur i)) ≤
    S.C * (‖z‖ / S.width i) + 2 * exp (-(100*S.s)) * (S.width i / S.blur i)

open Classical in
/-- Implement a translation with controlled clipped error, fixing zero exactly. -/
def jet (z : V ι) : Equiv.Perm S.label :=
  if z = 0 then Equiv.refl _ else Classical.epsilon (S.JetGood i z)

theorem jet_cost (hs : 1 ≤ S.s) (z : V ι) :
    (𝔼 x, min 1 (‖S.msg i x + z - S.msg i (S.jet i z x)‖ / S.blur i)) ≤
      S.C * (‖z‖ / S.width i) + 2 * exp (-(100*S.s)) * (S.width i / S.blur i) := by
  unfold jet
  have hw : 0 < S.width i := Ink.width_pos ..
  have hb : 0 < S.blur i := Ink.blur_pos ..
  split
  · rename_i hz
    subst z
    simp; positivity
  · have fine : (S.t.width ι).Fine (fun x => (S.width i)⁻¹ • S.msg i x)
        (exp (-(100*S.s))) :=
      Ink.Sample.fine _ _ _ _ _ hw (by linarith)
    obtain ⟨e,he⟩ := (S.t.width ι).translate fine ((S.width i)⁻¹ • z) (div_pos hb hw)
    change S.JetGood i z _
    refine Classical.epsilon_spec ⟨e,?_⟩
    unfold JetGood
    have scale (a : ℝ) : (S.width i)⁻¹ * a / (S.blur i / S.width i) = a / S.blur i := by
      field_simp
    simp only [← smul_add, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hw.le, scale] at he
    rw [← div_eq_inv_mul, div_div_eq_mul_div, mul_div_assoc] at he
    exact he

namespace Pattern

variable {S} [Fintype ρ] (P : S.Pattern)

def shift (x : ρ → V ι) (i : ρ) : V ι :=
  ∑ j, P.F i j *ᵥ x j

lemma shift_congr (x y : ρ → V ι) (i : ρ)
    (h : ∀ j, P.F i j ≠ 0 → x j = y j) : P.shift x i = P.shift y i := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases h0 : P.F i j = 0
  · simp [h0]
  · rw [h j h0]

def lin : (ρ → V ι) ≃ₗ[ℝ] (ρ → V ι) :=
  LinearEquiv.ofBijective {
    toFun x i := x i + P.shift x i
    map_add' x y := by
      funext i
      simp only [Pi.add_apply, shift, mulVec_add, Finset.sum_add_distrib]
      abel
    map_smul' c x := by funext i; simp [shift, mulVec_smul, smul_add, Finset.smul_sum] }
    (triangular_add S.level _ fun i x y h => by
      simp [P.shift_congr x y i fun j hj => h j (P.lower hj)])

lemma lin_apply (x : ρ → V ι) (i : ρ) : P.lin x i = x i + P.shift x i := rfl

/-- Packet recoding permutation. -/
def spray : Equiv.Perm (ρ → S.label) :=
  Equiv.ofBijective (fun x i => S.jet i (P.shift (S.points x) i) (x i))
    (triangular_perm S.level _ fun i _ _ h =>
      congrArg (S.jet i) (P.shift_congr _ _ _ fun j h0 =>
        congrArg (S.msg j) (h j (P.lower h0))))

lemma spray_apply (x : ρ → S.label) (i : ρ) :
    P.spray x i = S.jet i (P.shift (S.points x) i) (x i) := rfl

lemma spray_congr (x y : ρ → S.label) (i : ρ) (hi : x i = y i)
    (h : ∀ j, P.F i j ≠ 0 → x j = y j) : P.spray x i = P.spray y i := by
  rw [spray_apply, spray_apply, hi, P.shift_congr (S.points x) (S.points y) i fun j hj =>
    congrArg (S.msg j) (h j hj)]

lemma spray_fix (x : ρ → S.label) (i : ρ) (hi : ∀ j, P.F i j = 0) :
    P.spray x i = x i := by simp [spray_apply, shift, hi, jet]

private theorem expect_coord_le [DecidableEq ρ] {X : Type} [Fintype X] [Nonempty X]
    (f : (ρ → X) → ℝ) (i : ρ) {r : ℝ}
    (h : ∀ x, (𝔼 y, f (Function.update x i y)) ≤ r) : (𝔼 x, f x) ≤ r := by
  let σ : ((ρ → X) × X) → ((ρ → X) × X) :=
    fun (x,y) => (Function.update x i y, x i)
  have hσ : Function.Involutive σ := by rintro ⟨x,y⟩; simp [σ]
  have h' := Fintype.expect_equiv hσ.toPerm (fun p => f (Function.update p.1 i p.2))
    (fun p => f p.1) (by intro; rfl)
  simp only [← Finset.univ_product_univ, Finset.expect_product,
    Finset.expect_const Finset.univ_nonempty] at h'
  rw [← h']
  exact Finset.expect_le Finset.univ_nonempty fun x _ => h x

lemma spray_cost [DecidableEq ρ] (hs : 1 ≤ S.s) (i : ρ) {r : ℝ}
    (hr : ∀ x, ‖P.shift (S.points x) i‖ / S.width i ≤ r) :
    (𝔼 x, min 1 (‖P.lin (S.points x) i - S.points (P.spray x) i‖ / S.blur i)) ≤
      S.C * r + 2 * exp (-(100*S.s)) * (S.width i / S.blur i) := by
  apply expect_coord_le _ i
  intro x
  have hc : 0 < S.C := (S.t.width ι).C_pos
  refine le_trans ?_ ((S.jet_cost i hs (P.shift (S.points x) i)).trans ?_)
  · apply Finset.expect_le_expect
    intro y _
    have e : P.shift (S.points (Function.update x i y)) i = P.shift (S.points x) i :=
      P.shift_congr _ _ _ fun j hj =>
        congrArg (S.msg j) <| Function.update_of_ne
          (fun e => (P.lower hj).ne (congrArg _ e)) ..
    rw [P.lin_apply]
    change min _ (‖_ - S.msg i (P.spray _ i)‖ / _) ≤ _
    rw [P.spray_apply, e]
    simp [points]
  · gcongr
    exact hr x

end Pattern
end Sprayer
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
