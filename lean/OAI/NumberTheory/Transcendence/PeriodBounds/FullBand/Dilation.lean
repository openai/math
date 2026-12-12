module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.LinearSymmetry
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic

/-!
# Dilation and digit shifts

API for dilation. Also inverse shift formula for restriction to a given ribbon.
Credits as usual (*Arithmetic estimates* and *p-adic Schanuel* etc.).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Filter LimitStates Matrix
open scoped Alphabet

variable [Digit] {α : Type} {B : Batch α} {t : Therm}

section

variable [FullBand.Core] [B.VanishingBatch]

section

variable {I : Type} [Finite I]

lemma BandFamily.Shows.dial {x : BandFamily B t I} {a} (hx : x.Shows a) (s) :
    (x.dial s).Shows (a.dial s) := by
  classical
  let := Fintype.ofFinite I
  exact hx.act (g := fun i => dialMatrix I (s i))
    (Eventually.of_forall fun _ => by simp [dialMatrix, isUnit_iff_isUnit_det])

namespace FullBand

omit [B.VanishingBatch] in
lemma dial_eq_act (a : FullBand B t I) (s) :
    a.dial s = a.act (fun i => dialMatrix I (s i)) := rfl

variable (a b : FullBand B t I) (s z : α → ℝ)

lemma length_dial :
    (a.dial s).length = a.length - algebraMap ℝ _ (t.width * Nat.card I) * B.eval s := by
  classical
  let := Fintype.ofFinite I
  rw [dial_eq_act, length_act]
  · rw [← B.eval_const_mul]
    simp [mul_assoc, dialMatrix, Real.log_pow, Nat.card_eq_fintype_card]
  · exact Eventually.of_forall fun _ => by simp [dialMatrix, isUnit_iff_isUnit_det]

lemma dial_dial :
    (a.dial s).dial z = a.dial (s + z) := by
  classical
  let := Fintype.ofFinite I
  rw [dial_eq_act, dial_eq_act, dial_eq_act, ← act_mul]
  · congr 1
    funext i
    simp [dialMatrix, Real.exp_add, smul_smul]
  all_goals exact Eventually.of_forall fun _ => by simp [dialMatrix, isUnit_iff_isUnit_det]

lemma dial_zero : a.dial 0 = a := by
  classical
  let := Fintype.ofFinite I
  rw [dial_eq_act]
  simpa [dialMatrix, Pi.one_def] using act_one a

lemma Dshift_dial {v : ℝ} (hv : 0 ≤ v) :
    (a.dial s).Dshift v (b.dial s) = a.Dshift v b := by
  classical
  let := Fintype.ofFinite I
  exact Dshift_act (g := fun i => dialMatrix I (s i))
    (Eventually.of_forall fun _ => by simp [dialMatrix, isUnit_iff_isUnit_det]) a b hv

lemma D_dial : (a.dial s).D (b.dial s) = a.D b :=
  a.Dshift_dial b s le_rfl

lemma sq_dial : (a.dial s).sq (b.dial s) = a.sq b := by
  classical
  let := Fintype.ofFinite I
  exact sq_act (g := fun i => dialMatrix I (s i))
    (Eventually.of_forall fun _ => by simp [dialMatrix, isUnit_iff_isUnit_det]) a b

lemma dial_le_dial : a.dial s ≤ b.dial s ↔ a ≤ b := by
  rw [le_iff, D_dial, ← le_iff]

def dialIso (s : α → ℝ) : FullBand B t I ≃o FullBand B t I where
  toFun a := a.dial s
  invFun a := a.dial (-s)
  left_inv a := by simp only [dial_dial, add_neg_cancel, dial_zero]
  right_inv a := by simp only [dial_dial, neg_add_cancel, dial_zero]
  map_rel_iff' := fun {a b} => dial_le_dial a b s

lemma dial_inf : (a ⊓ b).dial s = a.dial s ⊓ b.dial s :=
  (dialIso s).map_inf a b

lemma dial_sup : (a ⊔ b).dial s = a.dial s ⊔ b.dial s :=
  (dialIso s).map_sup a b

end FullBand
end

namespace FullBand

variable {I : Type} [Fintype I] [DecidableEq I]

lemma act_positive_scalar [StateSpace.ActLaw] (a : FullBand B t I) (s : α → ℝ) :
    a.act (fun i => Real.exp (s i) • 1) = a.dial s := by
  refine (a.shows.act ?_).eq_of_eventuallyEq (a.shows.dial s)
    (Eventually.of_forall fun i => StateSpace.act_positive_scalar _ _)
  exact Eventually.of_forall fun _ => by simp [isUnit_iff_isUnit_det]

lemma act_dial [StateSpace.ActLaw] {g : α → Matrix I I ℝ} (hg : ∀ᶠ i in B.U, IsUnit (g i))
    (a : FullBand B t I) (s : α → ℝ) : (a.dial s).act g = (a.act g).dial s := by
  rw [← act_positive_scalar, ← act_positive_scalar, ← act_mul hg _,
    ← act_mul _ hg]
  · congr 1; funext i; simp
  all_goals exact Eventually.of_forall fun _ => by simp [isUnit_iff_isUnit_det]

variable [StateSpace.ComplexFacts]

lemma label_positive_scalar (a : ComplexBand B t I) (s : α → ℝ) :
    a.label (fun i => (Real.exp (s i) : ℂ) • 1) = a.dial s := by
  refine (a.shows.label ?_).eq_of_eventuallyEq (a.shows.dial s)
    (Eventually.of_forall fun i => StateSpace.label_positive_scalar _ _)
  exact Eventually.of_forall fun _ => by simp [isUnit_iff_isUnit_det]

lemma wire_positive_scalar (a : ComplexBand B t I) (s : α → ℝ) :
    a.wire (fun i => (Real.exp (s i) : ℂ) • 1) = a.dial (-s) := by
  refine (a.shows.wire ?_).eq_of_eventuallyEq (a.shows.dial (-s))
    (Eventually.of_forall fun i => StateSpace.wire_positive_scalar _ _)
  exact Eventually.of_forall fun _ => by simp [isUnit_iff_isUnit_det]

lemma label_dial {g : α → Matrix I I ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i))
    (a : ComplexBand B t I) (s : α → ℝ) : (a.dial s).label g = (a.label g).dial s := by
  rw [← label_positive_scalar, ← label_positive_scalar, ← label_mul hg _,
    ← label_mul _ hg]
  · congr 1; funext i; simp
  all_goals exact Eventually.of_forall fun _ => by simp [isUnit_iff_isUnit_det]

lemma wire_dial {g : α → Matrix I I ℂ} (hg : ∀ᶠ i in B.U, IsUnit (g i))
    (a : ComplexBand B t I) (s : α → ℝ) : (a.dial s).wire g = (a.wire g).dial s := by
  rw [← neg_neg s, ← wire_positive_scalar, ← wire_positive_scalar, ← wire_mul hg _,
    ← wire_mul _ hg]
  · congr 1; funext i; simp
  all_goals exact Eventually.of_forall fun _ => by simp [isUnit_iff_isUnit_det]

end FullBand
end

namespace FullBand

variable [Numeric] [B.VanishingBatch]

lemma restrict_tick {I : Type} [Fintype I] [DecidableEq I]
    (a : FullBand B t I) (J : α → DigitBand I) (d : α → I → ℤ) :
    (a.act (fun i => diagonal (fun j => tick (d i j)))).restrict J =
      (a.restrict (fun i => (J i).shift (-d i))).relabel
        (fun i => ((J i).slide (-d i)).toEquiv.symm) := by
  let mat (d : α → I → ℤ) := fun i => diagonal (fun j => tick (d i j))
  have u d : ∀ᶠ i in B.U, IsUnit (mat d i) :=
    Eventually.of_forall fun _ => by
      rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr (fun _ _ => (tick_pos _).ne')
  have inv : mat (-d) * mat d = 1 := by
    funext i
    rw [Pi.mul_apply, Pi.one_apply]
    simp [mat, diagonal_mul_diagonal, inv_mul_cancel₀ (tick_pos _).ne', ← diagonal_one]
  have s := restrict_slide (a.act (mat d)) J (-d)
  rw [← act_mul (u (-d)) (u d), inv, act_one] at s
  simp only [Pi.neg_apply] at s
  rw [s]
  exact (Obj.relabel_symm_cancel (.addEquiv _) _).symm

lemma restrict_dial_tick {I : Type} [Finite I]
    (a : FullBand B t I) (J : α → DigitBand I) (d : α → ℤ) :
    (a.dial (fun i => d i * Real.log Digit.val)).restrict J =
      (a.restrict (fun i => (J i).shift (fun _ => -d i))).relabel
        (fun i => ((J i).slide (fun _ => -d i)).toEquiv.symm) := by
  classical
  let := Fintype.ofFinite I
  have m i : dialMatrix I (d i * Real.log Digit.val) = diagonal (fun _ => tick (d i)) := by
    rw [dialMatrix, ← Digit.log_tick_eq, Real.exp_log (tick_pos _)]
    ext j k
    by_cases j = k
    · subst k; simp
    · simp [*]
  rw [dial_eq_act, funext m]
  exact restrict_tick a J (fun i _ => d i)

end FullBand

/-- Relabeling for a common shift on all wires. -/
def Region.spool (J : Region) (I : Type) (d : ℤ) :
    Labels (J.all I) ≃+ Labels ((J.shift d).all I) :=
  (J.all I).slide (fun _ => d)

namespace FullBand

variable [Numeric] [B.VanishingBatch] {I : Type} [Finite I]

lemma onBand_dial_tick (a : FullBand B t I) (J : α → Region) (d : α → ℤ) :
    (a.dial (fun i => d i * Real.log Digit.val)).onBand J =
      (a.onBand (fun i => (J i).shift (-d i))).relabel
        (fun i => ((J i).spool I (-d i)).toEquiv.symm) :=
  restrict_dial_tick a _ _

lemma length_onBand_dial_tick (a : FullBand B t I) (J : α → Region) (d : α → ℤ) :
    ((a.dial (fun i => d i * Real.log Digit.val)).onBand J).length =
      (a.onBand (fun i => (J i).shift (-d i))).length := by
  rw [onBand_dial_tick]
  exact Obj.length_relabel (.addEquiv (fun i => ((J i).spool I (-d i)).symm)) _

end FullBand

end OAI.NumberTheory.Transcendence.PeriodBounds
