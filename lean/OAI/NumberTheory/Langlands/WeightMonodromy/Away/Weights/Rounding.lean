module

public import Mathlib.Data.ZMod.Basic
public import OAI.SetTheory.Langlands.Few
public import OAI.Combinatorics.Langlands.DigitLoss
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rounding a real slope on a finite register
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open Real Filter
open scoped Topology

namespace Rounding

open Combinatorics.Langlands SetTheory.Langlands

def modFloor (k : ℕ) (x : ℝ) : ZMod k := ⌊x⌋

variable {X : Type} {m k : ℕ}

def widen (C : ℝ) : ℕ :=
  (Set.Icc (-⌈C + 1⌉) ⌈C + 1⌉).ncard

lemma integer {f : X → ℤ} {g : X → ℝ} {C : ℝ} (h : Few m g)
    (d : ∀ x, |f x - g x| ≤ C) : Few (m * widen C) f := by
  have j : Few (widen C) (fun x => f x - ⌊g x⌋) := by
    apply Few.of_subset (S := Set.Icc (-⌈C + 1⌉) ⌈C + 1⌉)
    · intro x
      have e := abs_le.mp (d x)
      have l := Int.floor_le (g x)
      have u := Int.lt_floor_add_one (g x)
      have b := Int.le_ceil (C + 1)
      constructor <;> rw [← Int.cast_le (R := ℝ)] <;> push_cast <;> linarith
    · exact Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨Set.finite_Icc .., le_rfl⟩
  exact ((h.map Int.floor).add j).congr fun _ => add_sub_cancel ..

variable [NeZero k]

lemma val_bound (z : ZMod k) : (z.val : ℝ) < k := by exact_mod_cast z.val_lt

lemma val_modFloor {s : ℝ} (l : 0 ≤ s) (u : s ≤ 1) (z : ZMod k) :
    ((modFloor k (s * z.val)).val : ℤ) = ⌊s * z.val⌋ := by
  rw [modFloor, ZMod.val_intCast]
  apply Int.emod_eq_of_lt (Int.floor_nonneg.mpr (by positivity))
  rw [Int.floor_lt, Int.cast_natCast]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) u) (val_bound z)

def cap (a : ℝ) : ℝ :=
  logSize (Set.Icc (0 : ℤ) ⌈a⁻¹⌉)

lemma fiber {a s : ℝ} (ha : 0 < a) (l : a ≤ s) (u : s ≤ 1) (z : ZMod k) :
    logSize {x : ZMod k | modFloor k (s * x.val) = z} ≤ cap a := by
  have hs := ha.trans_le l
  refine logSize_le_of_injOn (fun x => x.val - ⌈z.val / s⌉) ?_ ?_ (Set.finite_Icc ..)
  · intro x hx
    have e : (z.val : ℤ) = ⌊s * x.val⌋ :=
      hx ▸ val_modFloor hs.le u x
    have l' : (z.val : ℝ) ≤ s * x.val := by
      exact_mod_cast (e.symm ▸ Int.floor_le (s * x.val) :
        ((z.val : ℤ) : ℝ) ≤ _)
    constructor
    · rw [sub_nonneg, Int.ceil_le, Int.cast_natCast, div_le_iff₀ hs, mul_comm]
      exact l'
    · rw [← Int.cast_le (R := ℝ)]
      push_cast
      apply le_trans _ (Int.le_ceil _)
      apply le_trans (b := s⁻¹) _ ((inv_le_inv₀ hs ha).mpr l)
      calc
        _ ≤ x.val - z.val / s := by gcongr; exact Int.le_ceil _
        _ ≤ _ := by
          have h := Int.lt_floor_add_one (s * x.val)
          rw [← e, Int.cast_natCast] at h
          field_simp
          linarith
  · intro x _ y _ e
    exact ZMod.val_injective _ (Int.ofNat_inj.mp (sub_left_inj.mp e))

variable {ε s : ℝ}

def MildGood (m k : ℕ) (ε : ℝ) : Prop :=
  1 + log (↑(m * widen 3)) ≤ ε * log k

lemma mild (ok : MildGood m k ε) (small : |s| * k ≤ 1)
    (f g : X → ℝ) (z : X → ZMod k)
    (h : Few m (fun x => f x - g x - s * (z x).val)) :
    1 + logSize (Set.range fun x => modFloor k (f x) - modFloor k (g x)) ≤ ε * log k := by
  have h' : Few (m * widen 3) (fun x => ⌊f x⌋ - ⌊g x⌋) := by
    apply integer h
    intro x
    have e : |s * (z x).val| ≤ 1 := by
      rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul_of_nonneg_left (val_bound _).le (abs_nonneg _)).trans small
    rw [Int.cast_sub]
    have hs := abs_le.mp e
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (f x), Int.floor_le (g x),
      Int.lt_floor_add_one (f x), Int.lt_floor_add_one (g x)]
  have h'' : Few (m * widen 3) (fun x => modFloor k (f x) - modFloor k (g x)) :=
    (h'.map fun i => (i : ZMod k)).congr fun _ => Int.cast_sub ..
  exact (add_le_add le_rfl (log_nat_mono h''.ncard_le)).trans ok

def LoudGood (d m k : ℕ) (ε a : ℝ) : Prop :=
  1 + (log (↑(m * widen (d + 1))) +
    1000 * (matchLoss (ZMod k) + cap a)) ≤ ε * log k

open scoped Pointwise in
lemma loud (hm : SparseMatching) {a : ℝ} {d : ℕ} (ok : LoudGood d m k ε a)
    (ha : 0 < a) (l : a ≤ s) (u : s ≤ 1)
    (f : Fin d → X → ℝ) (z : X → ZMod k)
    (h : Few m (fun x => (∑ i, f i x) - s * (z x).val)) :
    ∃ e : Equiv.Perm (ZMod k),
      1 + logSize (Set.range fun x => (∑ i, modFloor k (f i x)) - e (z x)) ≤ ε * log k := by
  obtain ⟨e, he⟩ := hm (fun y : ZMod k => modFloor k (s * y.val)) rfl (cap a)
    (fiber (k := k) ha l u)
  have j : Few (m * widen (d + 1))
      (fun x => (∑ i, ⌊f i x⌋) - ⌊s * (z x).val⌋) := by
    apply integer h
    intro x
    rw [Int.cast_sub, Int.cast_sum, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    have dist (x : ℝ) : |⌊x⌋ - x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
    refine (abs_sub ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans ?_) (dist _))
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => dist (f i x)
  have j' := log_nat_mono (j.map fun i => (i : ZMod k)).ncard_le
  refine ⟨e, (add_le_add le_rfl ((logSize_mono ?_).trans
    ((logSize_sub_le ..).trans (add_le_add j' he)))).trans ok⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨_, Set.mem_range_self x, _, Set.mem_range_self (z x), by simp [modFloor]⟩

theorem mild_eventually (m : ℕ) (h : 0 < ε) : ∀ᶠ k in atTop, MildGood m k ε :=
  ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop h).eventually
    (eventually_ge_atTop _)

theorem loud_eventually (d m : ℕ) (a : ℝ) (h : 0 < ε) :
    ∀ᶠ k in atTop, LoudGood d m k ε a := by
  have ht : Tendsto (fun k : ℕ => log k) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun k : ℕ => 1 + log k) atTop atTop := tendsto_atTop_mono
    (fun k => le_add_of_nonneg_left zero_le_one) ht
  let C := 1 + log (↑(m * widen (d + 1))) + 1000 * (1 + cap a)
  filter_upwards [eventually_gt_atTop 0,
      (ht.const_mul_atTop h).eventually (eventually_ge_atTop (2 * C + ε)),
      hs.eventually (isLittleO_log_id_atTop.bound (show 0 < ε / 2000 by positivity))]
    with k hk h₁ h₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq,
      abs_of_nonneg (add_nonneg zero_le_one (log_nat_nonneg _))] at h₂
  have : NeZero k := ⟨hk.ne'⟩
  rw [LoudGood, matchLoss, Nat.card_eq_fintype_card, ZMod.card]
  dsimp only [C] at h₁
  linarith only [h₁, (le_abs_self _).trans h₂]

end Rounding
end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
