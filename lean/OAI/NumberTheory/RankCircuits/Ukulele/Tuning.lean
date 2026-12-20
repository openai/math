module
public import OAI.NumberTheory.RankCircuits.Ukulele.Open

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive)

variable {A B : ActiveMat z.E}

/-- Choose denominator within 1 of inf. -/
@[internal] def tuning (A : ActiveMat z.E) : z.k.K :=
  ★(Classical.epsilon fun c => Clear A c (rowPrice A + 1))

theorem tuning_clears (A : ActiveMat z.E) :
    NF.Clears A (z.tuning A) (NF.price A + 1) := by
  have i : HFinite (Active z.E) := inferInstance
  standardize with i
  exact Classical.epsilon_spec (rowPrice_exists (lt_add_one _))

/-- Internal cutoff beyond client range. -/
@[internal] def Tuned (A : ActiveMat z.E) :=
  NF.price A ≤ hsqrt radixCopies

@[legal] theorem legal_tuned : Legal z.Tuned := by
  apply IsPredicate.legal
  unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

theorem tuned (h : heightS.Mod (NF.price A)) : z.Tuned A := by
  unfold Tuned
  trop

theorem tuned_add (a : heightS.Mod (NF.price A)) (b : heightS.Mod (NF.price B)) :
    z.Tuned (A+B) := by
  have h : NF.price (A+B) ≤ NF.price A + NF.price B + 1 := by
    have i : HFinite (Active z.E) := inferInstance
    standardize with i; exact rowPrice_add ..
  exact z.tuned (by trop [NF.price_nonneg (A+B)])

theorem tuned_mul (a : heightS.Mod (NF.price A)) (b : heightS.Mod (NF.price B)) :
    z.Tuned (A*B) :=
  z.tuned (by trop [NF.price_mul A B,NF.price_nonneg (A*B)])

private theorem room (p x : ℝˢ) (a : p ≤ hsqrt radixCopies) (n : 0 ≤ x)
    (u : x ≤ p + 1) : Long x := by trop

/-- Tuned ⇒ clearing denominator acts by unit. -/
theorem tuning_bijective (h : z.Tuned A) : (z.chords.root (z.tuning A)).Bijective :=
  let c := z.tuning_clears A
  Hom.isUnit_iff.mp (z.whole_unit _ c.whole c.ne (room _ _ h (z.home_nn _) c.home))

/-- Tuned and full ⇒ cleared matrix acts by unit. -/
theorem tuning_full (h : z.Tuned A) (f : NF.Full A) :
    (z.chords.play (z.tuning A • A)).Bijective := by
  have c := z.tuning_clears A
  apply Hom.isUnit_iff.mp
  apply z.chords_unit c.integral _ (room _ _ h (by standardize; exact rowHt_nonneg _) c.ht)
  have n := c.ne
  have i : HFinite (Active z.E) := inferInstance
  standardize with i f n
  let := @Fintype.ofFinite _ i
  intro x y g
  simp only [Matrix.smul_mulVec] at g
  exact f (smul_right_injective _ n g)

end OAI.NumberTheory.RankCircuits.Archive
