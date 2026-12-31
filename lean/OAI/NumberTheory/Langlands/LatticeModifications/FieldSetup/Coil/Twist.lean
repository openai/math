module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-!
# Turns of framed lattices
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

open Matrix _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes}
local notation "R" => FrameC p
local notation "K" => Tilt p (Cp p)
local notation "P" => (p.val : ℝ)

lemma turn_ideal (k : ℤ) {x : R} {d : ℝ} :
    turn p k x ∈ Fr.ideal p (P ^ k * d) ↔ x ∈ Fr.ideal p d := by
  rw [Fr.ideal, mul_div_assoc]; exact Frame.frob_zpow_mem_ideal _

lemma turn_isInt (k : ℤ) {x : R} {d : ℝ} :
    Fr.IsInt (P ^ k * d) (turn p k x) ↔ Fr.IsInt d x := by
  let e : AinfC p ≃+* AinfC p := Witt.frob ^ k
  rw [Fr.IsInt, e.surjective.exists]
  refine exists_congr fun a ↦ ?_
  have h : turn p k (algebraMap _ R a) = algebraMap _ _ (e a) :=
    Frame.frob_zpow_algebraMap ..
  rw [← h, ← map_sub, turn_ideal]

lemma all_int {q : ℤ → Prop} (h0 : q 0) (h : ∀ k, q (1+k) ↔ q k) (k : ℤ) : q k := by
  induction k using Int.induction_on with
  | zero => exact h0
  | succ n ih => rw [add_comm, h]; exact ih
  | pred n ih => rw [← h, add_comm, sub_add_cancel]; exact ih

lemma turn_of (k : ℤ) (x : Laurent p (unitBall K)) :
    turn p k (Frame.of x) = Frame.of ((Laurent.frob ^ k) x) := by
  induction k using all_int
  · rw [turn_zero, zpow_zero]; rfl
  · rw [turn_add, turn_one, zpow_add, zpow_one]
    change _ = Frame.of (Laurent.frob _) ↔ _
    rw [← Frame.frob_of, Frame.frob.injective.eq_iff]
    rfl

lemma turn_fixed (k : ℤ) {x : R} (h : Frame.frob x = x) :
    turn p k x = x := by
  induction k using all_int
  · exact turn_zero ..
  · rw [turn_add, turn_one]
    nth_rw 2 [← h]; exact Frame.frob.injective.eq_iff

lemma turn_q (k : ℤ) (x : ℚ_[p.val]) :
    turn p k (algebraMap _ R x) = algebraMap _ _ x := by
  apply turn_fixed
  change Frame.frob (Frame.of (algebraMap _ _ x)) = _
  rw [Frame.frob_of, Laurent.frob_algebraMap]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma twist_apply (k : ℤ) (g : Fr p ι) (i j) :
    (twist p k g).val i j = turn p k (g.val i j) := rfl

lemma twist_zero (g : Fr p ι) :
    twist p 0 g = g := by
  ext; exact turn_zero ..

lemma twist_add (k n : ℤ) (g : Fr p ι) :
    twist p (k+n) g = twist p k (twist p n g) := by
  ext; exact turn_add ..

lemma twist_scalar (k : ℤ) (x : Rˣ) :
    twist p k (GeneralLinearGroup.scalar ι x) =
      GeneralLinearGroup.scalar ι (ft p k x) :=
  GeneralLinearGroup.map_scalar ..

lemma twist_rat (k : ℤ) (g : GL ι ℚ_[p.val]) :
    twist p k (Fr.rat g) = Fr.rat g := by
  ext; exact turn_q ..

lemma twist_subAt (k : ℤ) {g h : Fr p ι} {d : ℝ} :
    Fr.SubAt (P ^ k * d) (twist p k g) (twist p k h) ↔ Fr.SubAt d g h := by
  rw [Fr.SubAt, ← map_inv, ← map_mul]
  simp only [Fr.SubAt, Fr.IntM, twist_apply, turn_isInt]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
