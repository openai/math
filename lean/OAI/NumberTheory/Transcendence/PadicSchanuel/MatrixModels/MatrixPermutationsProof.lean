module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.MatrixPermutations
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.EquivariantEncoding
import OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels.ApproximateEquivalence

/-!
# Construction of the matrix permutations

Use the finite block encoding to build the exact action. A matching replaces the
approximate identification of binary labels with cyclic addresses by a bijection.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
noncomputable section
namespace DeviceProof

open OAI.NumberTheory.Transcendence.Schanuel
open OAI.Analysis Matrix Filter Topology

variable {ι I : Type} {L : ℕ}

def span (n : ℕ) : ℕ := n.sqrt + 1

lemma cheap {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b) (C : ℕ) :
    s.eval (fun i ↦ Real.log (↑(C ^ span (b i)))) = 0 := by
  have vanish : s.eval (fun i ↦ Real.sqrt (b i)) = 0 := by
    obtain ⟨t, ht⟩ := w.lim
    apply s.eval_eq_zero_iff.mpr
    have h := (w.null.mul ht).sqrt
    rw [zero_mul, Real.sqrt_zero] at h
    exact h.congr (fun i ↦ by rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (s.nonneg _)])
  have vanish' : s.eval (fun i ↦ ((b i).sqrt : ℝ)) = 0 := by
    apply le_antisymm
    · rw [← vanish]
      exact s.eval_mono (.of_forall fun i ↦ Real.le_sqrt_of_sq_le
        (by rw [sq]; exact_mod_cast Nat.sqrt_le (b i)))
    · exact s.eval_nonneg (.of_forall fun _ ↦ Nat.cast_nonneg _)
  simp only [Nat.cast_pow, Real.log_pow, span, Nat.cast_add]
  rw [Scale.eval_mul_const, Scale.eval_add, vanish', eval_const w.null, add_zero]
  simp

variable [Fintype I]

structure Efficient {n : ℕ} (d : Ledger L n I) : Prop where
  carries : d.tariff.Light ((4 ^ Fintype.card (I ⊕ I)) ^ span n)
  count : d.count ≤ (2 * L ^ Fintype.card (I ⊕ I)) ^ span n

lemma existsEfficient (L n : ℕ) [Fact L.Prime] :
    ∃ d : Ledger L n I, Efficient d := by
  obtain ⟨t, ht, tiles⟩ :=
    OAI.NumberTheory.RadixEnumeration.plan (I ⊕ I) L (span n) (span n) (depth L n)
      ((depth_le L n).trans (Nat.lt_succ_sqrt n).le)
  obtain ⟨p, hp, s, sum, blocks⟩ := tiles (lampSize n I)
  refine ⟨⟨t, p, s, blocks, sum⟩, ⟨ht, hp.trans ?_⟩⟩
  let m := L ^ depth L n
  let r := Fintype.card (I ⊕ I)
  have le : lampSize n I / m ^ r ≤ L ^ r := by
    apply Nat.div_le_of_le_mul
    rw [lampSize, pow_mul, show 2 * Nat.card I = r by simp [r, two_mul, Nat.card_eq_fintype_card],
      ← mul_pow]
    exact Nat.pow_le_pow_left (lt_pow_depth_mul L n).le _
  rw [mul_pow]
  refine le_trans ?_
    (Nat.mul_le_mul_right ((L ^ r) ^ span n) (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := span n))))
  rw [Nat.succ_mul, add_comm]
  exact add_le_add le_rfl (le.trans (Nat.le_self_pow (by simp [span]) _))

section

variable {n : ℕ} (d : Ledger L n I)

/-- Ideal lamp coding. -/
def encode (x : ComplexDigits n I) : Lamp n I :=
  d.bill (toPrimePowerLabels L x)

def decode (y : Lamp n I) : ComplexDigits n I :=
  toBinaryLabels (d.code y)

/-- Actual lamp coding. -/
def lamp : ComplexDigits n I ≃ Lamp n I :=
  straighten (card_lamp n I).symm (encode d) (decode d)

end

section

variable {s : Scale ι} {b : ι → ℕ} (w : CompatibleRadixScale s b)
  (d : ∀ i, Ledger L (b i) I) (h : ∀ i, Efficient (d i))
include w h

lemma quasi_bill : s.QuasiAdditive (fun i ↦ (d i).bill) := by
  apply Scale.Thin.of_encard_bound _ (cheap w (4 ^ Fintype.card (I ⊕ I))).le
  refine .of_forall fun i ↦ ?_
  obtain ⟨c, hc, hcarries⟩ := (h i).carries
  refine (Set.encard_le_encard (t := Int.cast '' (c : Set ℤ)) ?_).trans
    ((Set.encard_image_le ..).trans (by simpa using (Nat.cast_le (α := ENat)).mpr hc))
  rintro _ ⟨⟨x,y⟩, rfl⟩
  refine ⟨_, hcarries (Ledger.coords x) (Ledger.coords y), ?_⟩
  simp [Ledger.bill, Ledger.price]

lemma tag : s.Thin (fun i ↦ (d i).tag) := by
  apply Scale.Thin.of_encard_bound _ (cheap w (2 * L ^ Fintype.card (I ⊕ I))).le
  refine .of_forall fun i ↦ (Set.encard_le_encard (Set.subset_univ _)).trans ?_
  simpa using (Nat.cast_le (α := ENat)).mpr (h i).count

lemma audit : s.Near (fun i y ↦ (d i).bill ((d i).code y)) (fun _ y ↦ y) := by
  apply Scale.Near.symm
  exact ((tag w d h).comp_left (fun i ↦ (d i).start)).congr
    (fun i y ↦ eq_sub_of_add_eq ((d i).balance y))

lemma quasi_encode : s.QuasiAdditive (fun i ↦ encode (d i)) :=
  (quasi_bill w d h).comp (w.quasi_toPrimePowerLabels L I)

variable [Fact L.Prime]

lemma encode_toBinaryLabels : s.Near (fun i y ↦ encode (d i) (toBinaryLabels y)) (fun i ↦ (d i).bill) :=
  (quasi_bill w d h).map_near (w.near_toPrimePowerLabels_toBinaryLabels L I)

lemma encode_decode :
    s.Near (fun i y ↦ encode (d i) (decode (d i) y)) (fun _ y ↦ y) :=
  ((encode_toBinaryLabels w d h).comp_right (fun i ↦ (d i).code)).trans (audit w d h)

lemma near_lamp : s.Near (fun i x ↦ lamp (d i) x) (fun i ↦ encode (d i)) :=
  near_straighten (fun i ↦ (card_lamp (b i) I).symm) (quasi_encode w d h) (encode_decode w d h)

lemma near_decode : s.Near (fun i y ↦ (lamp (d i)).symm y) (fun i ↦ decode (d i)) :=
  near_straighten_symm (fun i ↦ (card_lamp (b i) I).symm)
    (quasi_encode w d h) (encode_decode w d h)

lemma quasi_lamp : s.QuasiAdditive (fun i x ↦ lamp (d i) x) :=
  (near_lamp w d h).symm.quasi (quasi_encode w d h)

lemma code_lamp :
    s.Near (fun i x ↦ (d i).code (lamp (d i) x)) (fun _ x ↦ toPrimePowerLabels L x) := by
  refine ((w.near_toPrimePowerLabels_toBinaryLabels L I).symm.comp_right (fun i x ↦ (d i).code (lamp (d i) x))).trans ?_
  exact (w.quasi_toPrimePowerLabels L I).map_near (((near_decode w d h).symm.comp_right
    (fun i x ↦ lamp (d i) x)).congr_right (fun _ _ ↦ Equiv.symm_apply_apply ..))

/-- A lamp operation audited against a matrix. -/
lemma deliver (M : ∀ i, Matrix I I (R L (b i))) (act : ∀ i, Lamp (b i) I → Lamp (b i) I)
    (ha : s.Near act (fun i y ↦ (d i).bill (labelMap (M i) ((d i).code y)))) :
    s.Near (fun i x ↦ (lamp (d i)).symm (act i (lamp (d i) x))) (fun i ↦ approximateAction (M i)) := by
  have earn := (ha.comp_right (fun i x ↦ lamp (d i) x)).trans
    ((quasi_bill w d h).map_near ((quasi_labelMap M).map_near (code_lamp w d h)))
  have approximateAction := ((near_lamp w d h).comp_right (fun i ↦ approximateAction (M i))).trans
    ((encode_toBinaryLabels w d h).comp_right (fun i x ↦ labelMap (M i) (toPrimePowerLabels L x)))
  exact ((quasi_lamp w d h).symm.map_near (earn.trans approximateAction.symm)).congr_right
    (fun _ _ ↦ Equiv.symm_apply_apply ..)

end

lemma solution (L : ℕ) [Fact L.Prime] (I : Type) [Fintype I] [DecidableEq I] :
    ∃ d : ∀ b, MatrixPermutationModel L I b, MatrixPermutationModel.Good d := by
  choose d h using existsEfficient (I := I) L
  refine ⟨fun b ↦ (d b).device (lamp (d b)), ⟨fun b ↦ (d b).correct _, ?_, ?_, ?_⟩⟩
  · intro ι s b w g
    apply deliver w (fun i ↦ d (b i)) (fun i ↦ h (b i)) (fun i ↦ (g i)⁻¹.val)
      (fun i ↦ (d (b i)).turn (g i)⁻¹.val)
    simpa only [Ledger.code_turn] using
      (audit w (fun i ↦ d (b i)) (fun i ↦ h (b i))).symm.comp_right
        (fun i ↦ (d (b i)).turn (g i)⁻¹.val)
  · intro ι s b w
    exact quasi_lamp w (fun i ↦ d (b i)) (fun i ↦ h (b i))
  · intro ι s b w j v
    apply deliver w (fun i ↦ d (b i)) (fun i ↦ h (b i)) _
      (fun i ↦ (d (b i)).payment j (v i))
    exact ((tag w (fun i ↦ d (b i)) (fun i ↦ h (b i))).comp_left
      (fun i ↦ (d (b i)).share j)).congr
        (fun i y ↦ (add_sub_cancel_right _ _).symm)

end DeviceProof
end

public theorem hasMatrixPermutationModels : HasMatrixPermutationModels :=
  ⟨DeviceProof.solution⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MatrixModels
