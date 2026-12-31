module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import OAI.Combinatorics.Langlands.LogSize

/-!
# A finite dial

Rounding in a finite cyclic group, for the P7 LT mask.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open Combinatorics.Langlands

/-- Nearest `p`-th tick of a circle. -/
def tick (p : ℕ) : UnitAddCircle → ZMod p :=
  Function.Periodic.lift (f := fun x : ℝ => (round (p*x) : ZMod p)) (by
    intro x; dsimp; rw [mul_add,mul_one,round_add_natCast]; simp)

lemma tick_coe (p : ℕ) (x : ℝ) : tick p x = (round (p*x) : ZMod p) := rfl

variable (p : ℕ) [NeZero p]

lemma tick_add (x : UnitAddCircle) (z : ZMod p) :
    tick p (x + z.toAddCircle) = tick p x + z := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective z
    rw [ZMod.toAddCircle_intCast, ← AddCircle.coe_add, tick_coe,tick_coe,mul_add,
      mul_div_cancel₀ _ (show (p:ℝ) ≠ 0 by exact_mod_cast NeZero.ne p), round_add_intCast, Int.cast_add]

lemma tick_error (x : UnitAddCircle) :
    p * ‖x - (tick p x).toAddCircle‖ ≤ (1 : ℝ)/2 := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
    let y := x - (round (p*x) : ℝ)/p
    have err : p * |y| ≤ (1 : ℝ)/2 := by
      rw [← abs_of_pos (show (0:ℝ) < p by positivity), ← abs_mul]
      unfold y
      rw [mul_sub,mul_div_cancel₀ _ (by positivity)]
      exact abs_sub_round _
    rw [tick_coe,ZMod.toAddCircle_intCast, ← AddCircle.coe_sub]
    have h : |y| ≤ |(1 : ℝ)|/2 := by
      rw [abs_one]
      exact (le_mul_of_one_le_left (abs_nonneg _) hp).trans err
    rwa [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr h]

/-- Small circle values have boundedly many possibilities. -/
lemma small_residue (z : ZMod p) :
    ∃ i : ℤ, z = i ∧ |(i : ℝ)| = p * ‖z.toAddCircle‖ := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective z
  use j - p*round ((j : ℝ)/p)
  refine ⟨by simp, ?_⟩
  rw [ZMod.toAddCircle_intCast, UnitAddCircle.norm_eq]
  push_cast
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  conv => rhs; lhs; rw [← abs_of_pos hp]
  rw [← abs_mul, mul_sub,mul_div_cancel₀ _ hp.ne']


open Real Set

/-- Approximation within C ticks. -/
def Near (x : UnitAddCircle) (z : ZMod p) (C : ℝ) : Prop :=
  p * ‖x - z.toAddCircle‖ ≤ C

variable {p}
  {x y : UnitAddCircle} {z w : ZMod p} {C D : ℝ}

lemma Near.mono (h : Near p x z C) (le : C ≤ D) : Near p x z D :=
  le_trans h le

lemma Near.zero : Near p 0 0 0 := by simp [Near]

lemma Near.neg (h : Near p x z C) : Near p (-x) (-z) C := by
  simpa only [Near,map_neg,neg_sub_neg,norm_sub_rev z.toAddCircle] using h

lemma Near.add (h : Near p x z C) (k : Near p y w D) : Near p (x+y) (z+w) (C+D) := by
  unfold Near
  rw [map_add, add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_left (norm_add_le ..) (by positivity)).trans
    (by rw [mul_add]; exact add_le_add h k)

lemma Near.sub (h : Near p x z C) (k : Near p y w D) : Near p (x-y) (z-w) (C+D) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma Near.nsmul (h : Near p x z C) (m : ℕ) : Near p (m • x) (m • z) (m * C) := by
  induction m with
  | zero => simpa using (Near.zero (p := p))
  | succ m ih => simpa [succ_nsmul,add_mul] using ih.add h

lemma near_tick (p : ℕ) [NeZero p] (x : UnitAddCircle) :
    Near p x (tick p x) (1/2) := tick_error p x

lemma Near.sum {ι : Type*} {s : Finset ι} {f : ι → UnitAddCircle}
    {g : ι → ZMod p} (h : ∀ i ∈ s, Near p (f i) (g i) C) :
    Near p (∑ i ∈ s, f i) (∑ i ∈ s, g i) (s.card * C) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (Near.zero (p := p))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm (_*_)]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma logSize_near_zero (hp : 0 ≤ C) :
    logSize {z | Near p 0 z C} ≤ log (2*C+1) := by
  have hc : 0 ≤ ⌊C⌋ := Int.floor_nonneg.mpr hp
  have hf := logSize_image_le (fun i : ℤ => (i : ZMod p)) (Icc (-⌊C⌋) ⌊C⌋)
  refine (logSize_mono ?_).trans (hf.trans ?_)
  · intro z hz
    obtain ⟨i,hi,he⟩ := small_residue p z
    have ab : |i| ≤ ⌊C⌋ := Int.le_floor.mpr (by
      push_cast
      rw [he]
      simpa [Near] using (show Near p 0 z C from hz))
    exact ⟨i, abs_le.mp ab, hi.symm⟩
  · rw [logSize, ← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc,
      ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    apply log_le_log
    · exact_mod_cast (by omega : (0 : ℤ) < ⌊C⌋+1 - -⌊C⌋)
    · push_cast
      linarith [Int.floor_le C]

lemma logSize_near_few {X : Type*} {f : X → UnitAddCircle}
    {g : X → ZMod p} {S : Set UnitAddCircle} (hS : S.Finite)
    (hf : ∀ i, f i ∈ S) (hg : ∀ i, Near p (f i) (g i) C)
    (hp : 0 ≤ C) :
    logSize (range g) ≤ logSize S + log (2*C+2) := by
  rw [show 2*C+2=2*(C+1/2)+1 by ring]
  refine (logSize_mono ?_).trans ((logSize_add_le ..).trans
    (add_le_add (logSize_image_le (tick p) S hS) (logSize_near_zero (by positivity))))
  rintro _ ⟨i,rfl⟩
  have hi := (hg i).sub (near_tick p (f i))
  rw [sub_self] at hi
  exact ⟨_, ⟨_,hf i,rfl⟩, _, hi, add_sub_cancel ..⟩

lemma logSize_near_multiple {X : Type*} {f : X → UnitAddCircle}
    {g : X → ZMod p} (hg : ∀ i, Near p (f i) (g i) C)
    {m : ℕ} (hm : 0 < m) (hf : ∀ i, p * ‖m • f i‖ ≤ (1:ℝ))
    (hp : 0 ≤ C) :
    logSize (range g) ≤ 2 * log m + log (2*C+3) := by
  let proj (z : ZMod p) := (m • z, (m * z.val) / p)
  have inj : Function.Injective proj := by
    intro z w eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj eq
    have key (z : ZMod p) :
        m*z.val = (m • z).val + p*((m*z.val) / p) := by
      have hz : m • z = ((m*z.val : ℕ) : ZMod p) := by simp
      rw [hz,ZMod.val_natCast,Nat.mod_add_div]
    apply ZMod.val_injective
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [key z,key w,e₁,e₂]
  refine (logSize_le_of_injOn
      (t := {z | Near p 0 z (m*C+1)} ×ˢ (Finset.range m : Set ℕ))
      proj ?_ inj.injOn).trans ((logSize_prod_le ..).trans ?_)
  · rintro _ ⟨i,rfl⟩
    have he := ((hg i).nsmul m).sub (show Near p (m • f i) 0 1 by simpa [Near] using hf i)
    rw [sub_self, sub_zero] at he
    exact ⟨he, Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hm))⟩
  · refine (add_le_add_left (logSize_near_zero (by positivity)) _).trans ?_
    have hr : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [logSize,ncard_coe_finset,Finset.card_range]
    have hlog : log (2*(m*C+1)+1) ≤ log m + log (2*C+3) := by
      rw [← log_mul (by positivity) (by positivity)]
      exact log_le_log (by positivity) (by linarith)
    linarith

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
