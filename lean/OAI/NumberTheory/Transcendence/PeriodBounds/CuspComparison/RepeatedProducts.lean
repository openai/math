module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UniformCost
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.SmallOscillation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Fold

/-! # Stacking replicas
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

variable {A : Arena} {X Q : Type}

def copies (n : ℕ) (a : A X) : A (StateBlocks n → X) :=
  packPi (fun _ => a)

/-- Sum exponent on independent copies of both labels and lists. -/
def chant (n : ℕ) (p : X → Q → ℂ) (x : StateBlocks n → X) (q : StateBlocks n → Q) : ℂ :=
  ∑ i, p (x i) (q i)

open BundleLabels StateBlocks

private lemma copies_zero (a : A X) :
    copies 0 a = run peelZero.symm a := by
  apply label_injective
  rw [label_run, copies, label_packPi, Fintype.prod_unique]
  rfl

private lemma copies_succ (a : A X) (n : ℕ) :
    copies (n+1) a = run (peelPair n).symm (copies n a ⊠ copies n a) := by
  apply label_injective
  unfold copies
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi,
    ← (peel n).symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

omit [Digit] in
private lemma peelMap (f : X → Q) (n : ℕ) (x : StateBlocks (n+1) → X) :
    peelPair n (f ∘ x) = (f ∘ (peelPair n x).1, f ∘ (peelPair n x).2) :=
  rfl

lemma Lit.copies [Alphabet X] {a : A X} {t : Therm} {g : X → Q}
    (ha : Lit t g a) (n : ℕ) :
    Lit t (fun x => g ∘ x) (copies n a) := by
  induction n with
  | zero =>
    rw [copies_zero]
    apply ha.perm
    intro x y h
    apply peelZero.injective
    exact h
  | succ n ih =>
    rw [copies_succ]
    apply (ih.pack ih).perm
    intro x y h
    apply (peelPair n).injective
    rw [Function.comp_apply, Function.comp_apply, peelMap, peelMap,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h

variable (p : X → Q → ℂ)

omit [Digit] in
lemma chant_zero (x q) : chant 0 p x q = p (peelZero x) (peelZero q) := by
  rw [chant, Fintype.sum_unique]; rfl

omit [Digit] in
lemma chant_succ (n : ℕ) (x q) :
    chant (n+1) p x q =
      chant n p (peelPair n x).1 (peelPair n q).1 +
      chant n p (peelPair n x).2 (peelPair n q).2 := by
  rw [chant, ← (peel n).symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

lemma unperm {Y : Type} (e : Y ≃ X) (a : A X) : run e (run e.symm a) = a :=
  run_inv e.symm a

namespace Meter.Laws

variable [Fold A] {k toll} {m : Meter A} (L : Laws m k toll)
include L
variable [Alphabet Q] (u : ℝ)

private lemma no_bit (a : A (StateBlocks 0 → X)) (p : X → Q → ℂ) :
    m.fee u a (chant 0 p) = m.fee u (run peelZero a) p := by
  rw [L.fee_run, ← L.perm u a peelZero (Q := StateBlocks 0 → Q)]
  exact congrArg _ (funext fun _ => funext fun _ => chant_zero ..)

private lemma bit (n : ℕ) (a : A (StateBlocks (n+1) → X)) (p : X → Q → ℂ) :
    m.fee u a (chant (n+1) p) =
      m.fee u (run (peelPair n) a)
        (fun x (q : (_ → Q) × (_ → Q)) => chant n p x.1 q.1 + chant n p x.2 q.2) := by
  rw [L.fee_run, ← L.perm u a (peelPair n)]
  exact congrArg _ (funext fun x => funext fun q => chant_succ ..)

lemma fee_copies (n : ℕ) (a : A X) (p : X → Q → ℂ) :
    m.fee u (copies n a) (chant n p) =
      m.fee u a p * √(Nat.card (StateBlocks n)) := by
  induction n with
  | zero => rw [L.no_bit, copies_zero, unperm, Nat.card_unique, Nat.cast_one, Real.sqrt_one, mul_one]
  | succ n ih =>
    rw [L.bit, copies_succ, unperm]
    apply (sq_eq_sq₀ (L.nonneg ..) (mul_nonneg (L.nonneg ..) (Real.sqrt_nonneg _))).mp
    rw [L.pack, ih, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Nat.card_congr (peel n), Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
    push_cast
    ring

lemma fee_fold (j n : ℕ) (a : A (StateBlocks n → X)) (p : X → Q → ℂ) :
    m.fee u (A.foldMany j n a) p =
      m.fee u a (chant n p) / √(Nat.card (StateBlocks n)) := by
  induction n with
  | zero =>
    rw [L.no_bit, Nat.card_unique, Nat.cast_one, Real.sqrt_one, div_one, foldMany]
    rfl
  | succ n ih =>
    rw [foldMany, Equiv.trans_apply, Equiv.trans_apply, ih, L.fee_refold, L.bit, div_div,
      Nat.card_congr (peel n), Nat.card_prod, show Nat.card Bool = 2 by simp [Nat.card_eq_fintype_card]]
    push_cast
    rw [Real.sqrt_mul (by norm_num)]
    rfl

variable [Alphabet X] {t : Therm} {a : A X} {z : X → ℂ} {d r C : ℝ}

/-- On replicas of a lit point, a quiet bound at frequency size two
 controls every diffuse list. -/
lemma spread {S : Type} {g : X → S}
    (ha : Lit t g a) (hd : 0 ≤ d) (hr : 0 < r)
    (hz : ∀ x, ‖z x‖ ≤ r)
    (cal : m.Quiet t.u a z 2 C)
    (n : ℕ) {w : Q → StateBlocks n → ℂ}
    (hw : ∀ j, EvenList (fun q => w q j)) (df : Diffuse w d) :
    m.fee t.u (copies n a) (choir (chorus _ z) w) ≤
      (tax t d r + 2*C) * √(Nat.card (StateBlocks n)) := by
  apply L.dither (ha.copies n) hd hr (fun x i => hz (x i)) hw df
  intro R _ v hv vb
  change m.fee t.u _ (chant n (tone z v)) ≤ _
  rw [L.fee_copies]
  exact mul_le_mul_of_nonneg_right (cal R v hv vb) (Real.sqrt_nonneg _)

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

lemma deep {S : Type} {g : X → S}
    (ha : Lit t g a) (hd : 0 ≤ d) (hr : 0 < r)
    (hz : ∀ x, ‖z x‖ ≤ r)
    (cal : m.Quiet t.u a z 2 C) :
    m.Calm t.u a z d (tax t d r + 2*C) := by
  intro R _ v sym vb
  let w (x : R) (_ : StateBlocks 0) := v x
  have df : Diffuse w d := by
    intro b
    simp only [moment, dotProduct, massSq, Fintype.sum_unique, w,
      norm_mul, mul_pow, Law.avg_const_mul]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right vb (sq_nonneg _)
  have h := L.spread ha hd hr hz cal 0 (fun _ => sym) df
  rw [copies_zero, L.fee_run, Nat.card_unique, Nat.cast_one, Real.sqrt_one, mul_one] at h
  unfold tone
  simpa [choir, chorus, dotProduct, peelZero, w] using h

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
