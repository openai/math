module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hive.Fee
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Coal
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Cafe

/-!
# Hire short recuts

One two-row packet per short recut, the onset variants on one
of the two worker leaves. We keep the other leaf too, to
speak the trimmed-reserve language of the coupons.
Across packets constant sum of weights (independent of m).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hive
open Rates Filter FieldSetup Scope Real

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes}

variable {m : Micro} (k : Fin m.trunc) (c : Chip)

def pair : Stock m where
  Leaf := (bits k.val).leaves m
  worker z := z.val.getD (k,true)
  chip _ := c

lemma leaves : Fintype.card (pair k c).Leaf = 2 := by
  have e : (bits k.val).leaves m = {some (k,true), some (k,false)} := by
    ext (_|⟨j,(_|_)⟩)
    · simp [bits]
    all_goals simp [bits,Fin.ext_iff]
  change Fintype.card ↥((bits k.val).leaves m) = 2
  rw [Fintype.card_coe,e]
  simp

open Coal

variable (S) in
def ration (k : ℕ) (c : Chip) : ℝ :=
  factor S.clock k * c.width
variable (S) in
lemma ration_pos (k : ℕ) (c : Chip) : 0 < ration S k c :=
  mul_pos (factor_pos ..) c.width_pos

variable (S)

def allot (k : Fin m.trunc) (c : Chip) (j : Short m) : ℝ :=
  ration S k.val c / total m * m.prob j.val.val

lemma allot_pos (j : Short m) : 0 < allot S k c j :=
  mul_pos (div_pos (ration_pos ..) (total_pos m)) (m.prob_pos _)

def reel (k : Fin m.trunc) (c : Chip) : Reel S.clock where
  Packet := Short m
  Row _ := Bool
  summand _ := none
  rate j := ⟨allot S k c j / (m.M ^ 2 * m.workerAmp),
    div_pos (allot_pos ..) (mul_pos (pow_pos m.M_pos _) m.workerAmp_pos)⟩

lemma wt (j : Short m) : (reel S k c).wt m j = allot S k c j := by
  have := m.M_pos
  have := m.workerAmp_pos
  change _ * (_ / _) * _ = _
  field_simp

set_option backward.isDefEq.respectTransparency.types false in
lemma wts : ∑ j, (reel S k c).wt m j = ration S k.val c := by
  change ∑ j : Short m, (reel S k c).wt m j = _
  simp_rw [wt, allot]
  rw [← Finset.mul_sum, ← total, div_mul_cancel₀ _ (total_pos m).ne']

set_option backward.isDefEq.respectTransparency.types false in
lemma full : (reel S k c).total m = 2 * ration S k.val c := by
  rw [Reel.total, Fintype.sum_sigma]
  change ∑ j, ∑ _v : Bool, (reel S k c).wt m j = _
  simp [Finset.sum_add_distrib, wts, two_mul]

/-- As in `Rates.Coal`, but 1 detector tag (the main summand). -/
lemma rate_le (j : Short m) :
    ((reel S k c).rate j).val ≤ S.clock.workerRate c m (k,true) j.val.val := by
  have hf : ((2:ℝ)^(k.val+2))⁻¹ ≤ m.frac (k,true) := by
    have pos : 0 < 1 - ((2:ℝ)^m.trunc)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) m.trunc_pos.ne'))
    rw [Micro.frac, le_div_iff₀ pos]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  have hratio : factor S.clock k / total m ≤ share S.clock k := by
    rw [div_le_iff₀ (total_pos m)]
    refine (min_le_right ..).trans ?_
    exact mul_le_mul_of_nonneg_left (total_bound m) (by unfold share; positivity)
  have hs : ration S k c / total m ≤ S.clock.variantWidth c m (k,true) := by
    rw [ration,mul_comm, mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hratio c.width_pos.le).trans ?_
    unfold ClockData.variantWidth share
    rw [← mul_div_assoc]
    gcongr
  change allot S k c j / _ ≤ _
  rw [div_le_iff₀ (by positivity), ← mul_assoc, mul_comm _ (m.M ^ 2)]
  calc
    _ ≤ S.clock.variantWidth c m (k,true) * m.prob _ := mul_le_mul_of_nonneg_right hs (by positivity)
    _ ≤ S.clock.workerW c m (k,true) _ * m.workerAmp := by
      rw [← ClockData.workerW_width]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
        (neg_nonpos.mpr (m.recut_bounds j.val.property).1))
    _ ≤ _ := mul_le_mul_of_nonneg_right (m.le_wt (S.clock.workerW_pos ..)) m.workerAmp_pos.le

variable {S}

def hire (i : S.Leg) : Hire (pair k c) (reel S k c) where
  leaf _ := ⟨some (k,true), by simp [bits]⟩
  variant z := mode S i z.2
  recut z := z.1.val

lemma hired (i : S.Leg) : (hire k c i).Fits := by
  intro l r
  unfold Hire.usage
  by_cases h : ∃ z, (hire k c i).leaf z = l ∧ (hire k c i).row z = r
  · obtain ⟨z,rfl,rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)]
    · rw [ite_eq_left ⟨rfl,rfl⟩]
      exact rate_le S k c z.1
    · intro z' _ ne
      refine ite_eq_right fun e => ne ?_
      have e := e.2
      rcases z' with ⟨j',v'⟩
      rcases z with ⟨j,v⟩
      have ej : j' = j := Subtype.ext (congrArg (fun r => r.2.2) e)
      subst j'
      have ev : v' = v := by
        have e : mode S i v' = mode S i v := congrArg Prod.fst e
        cases v' <;> cases v <;> first | rfl | cases e
      rw [ev]
  · rw [Finset.sum_eq_zero (fun z _ => ite_eq_right (fun e => h ⟨z,e⟩))]
    positivity

set_option backward.isDefEq.respectTransparency.types false in
def level (S : FieldSetup F) (k : Fin m.trunc) (c : Chip) : (reel S k c).Levels :=
  fun z => if z.2 = true then 1 else 0

variable {K : LabelKit} (A : RateAtlas K) (τ : Tuner) (i : S.Leg)

def kiosk (s : ℝ) : Setup A τ S.chassis s where
  m := m
  w := pair k c
  R := reel S k c
  hire := hire k c i
  level := level S k c
  g := (reel S k c).plain

lemma fits {s : ℝ} (hbudget : Budget m s)
    (hc : 2 ≤ cap s) (hr : 2 * ration S k.val c ≤ cap s)
    (hm : 2 ≤ m.lg ^ 10) :
    (kiosk k c A τ i s).Fits := by
  refine ⟨?_, ?_, hired k c i⟩
  · change (reel S k c).Fit m s _ _
    refine ⟨hbudget, fun _ => ?_, by rw [full]; exact hr, fun z => ?_, ?_, fun z => Empty.elim z⟩
    · change (Fintype.card Bool : ℝ) ≤ _
      simpa using hc
    · change (↑(level S k c z) : ℝ) ≤ _
      unfold level
      have : 1 ≤ s ^ (0.25 : ℝ) := Real.one_le_rpow hbudget.one_lt.le (by norm_num)
      split <;> simp <;> linarith
    · change (Fintype.card Empty : ℝ) ≤ cap s
      simpa using (cap_pos s).le
  · change (Fintype.card (pair k c).Leaf : ℝ) ≤ m.lg ^ 10
    simpa [leaves] using hm

end OAI.NumberTheory.Langlands.LatticeModifications.Hive
