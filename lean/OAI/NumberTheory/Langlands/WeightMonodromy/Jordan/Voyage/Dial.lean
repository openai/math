module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Sail
import Mathlib.Tactic.Positivity

/-!
# Jordan grading parameter dial

A concrete pace. Age grid with active prefix. Rounding of slice offsets
for critical cells of sufficiently small height range.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

/-- Dial the accuracy R and maximum tilt height u·R⁶. -/
structure Dial where
  R : ℕ
  large : 8 ≤ R
  u : ℝ
  pos : 0 < u

namespace Dial

variable (p : Dial)

def r : ℝ := p.R
def mesh : ℕ := p.R ^ 6
def γ : ℝ := p.r⁻¹
def maxAlt : ℝ := p.r ^ 6 * p.u
def minAlt : ℝ := p.r ^ 4 * p.u
def step : ℝ := p.r ^ 3 * p.u
def thick : ℝ := p.r ^ 9 * p.u

theorem large_r : 8 ≤ p.r := by unfold r; exact_mod_cast p.large
theorem one_le : 1 ≤ p.r := (by norm_num : (1 : ℝ) ≤ 8).trans p.large_r
theorem r_pos : 0 < p.r := zero_lt_one.trans_le p.one_le

theorem gamma_pos : 0 < p.γ := inv_pos.mpr p.r_pos
theorem gamma_lt : p.γ < 1 := by unfold γ; exact inv_lt_one_of_one_lt₀ (by linarith [p.large_r])
theorem gamma_r : p.γ * p.r = 1 := inv_mul_cancel₀ p.r_pos.ne'

theorem gamma_step : p.γ * p.step = p.r ^ 2 * p.u := by
  rw [step, pow_succ', ← mul_assoc, ← mul_assoc, gamma_r, one_mul]

theorem gamma_min : p.γ * p.minAlt = p.step := by
  rw [minAlt, step, pow_succ', ← mul_assoc, ← mul_assoc, gamma_r, one_mul]

theorem step_pos : 0 < p.step := mul_pos (pow_pos p.r_pos _) p.pos
theorem step_min : p.step ≤ p.minAlt :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one_le (by decide)) p.pos.le
theorem min_max : p.minAlt ≤ p.maxAlt :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ p.one_le (by decide)) p.pos.le
theorem step_max : p.step ≤ p.maxAlt := p.step_min.trans p.min_max
theorem max_pos : 0 < p.maxAlt := p.step_pos.trans_le p.step_max

theorem thick_pos : 0 < p.thick := mul_pos (pow_pos p.r_pos _) p.pos

theorem R_pos : 0 < p.R := lt_of_lt_of_le (by decide) p.large
theorem mesh_pos : 0 < p.mesh := pow_pos p.R_pos _
theorem mesh_cast : (p.mesh : ℝ) = p.r ^ 6 := Nat.cast_pow ..

/-- Concrete pace, allowing zero-size late layers (for padding). -/
def pace : Pace where
  γ := p.γ
  nonneg := p.gamma_pos.le
  le_one := p.gamma_lt.le
  N := p.R * p.mesh
  N_pos := mul_pos p.R_pos p.mesh_pos
  stride := p.mesh
  stride_le := by
    rw [Nat.cast_mul, ← mul_assoc, ← r, gamma_r, one_mul]
  u := p.u
  margin := p.maxAlt
  fine := {p.step}
  thick := Set.Ici p.thick
  thin := insert 0 (Set.Ici p.step)

def age (i : ℕ) : ℝ := i / p.r ^ 6

def active : ℕ := p.mesh - p.R ^ 5

theorem age_mono : Monotone p.age :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (pow_nonneg p.r_pos.le _)

theorem age_zero : p.age 0 = 0 := by simp [age]
theorem age_end : p.age p.mesh = 1 := by rw [age, mesh_cast, div_self (pow_pos p.r_pos _).ne']

theorem active_le : p.active ≤ p.mesh := Nat.sub_le ..

theorem age_active : p.age p.active = 1 - p.γ := by
  have h : p.R ^ 5 ≤ p.mesh := pow_le_pow_right₀ p.R_pos (by decide)
  rw [age, active, Nat.cast_sub h, mesh_cast, Nat.cast_pow, ← r, γ]
  have := p.r_pos
  field_simp

theorem age_mem {i} (hi : i ≤ p.mesh) : p.age i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨p.age_zero.symm.trans_le (p.age_mono (Nat.zero_le _)), (p.age_mono hi).trans_eq p.age_end⟩

theorem age_gap (i) : (p.age (i+1) - p.age i) * p.maxAlt = p.u := by
  rw [age, age, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    maxAlt, ← mul_assoc, div_mul_cancel₀ _ (pow_pos p.r_pos _).ne', one_mul]

/-- For an age cell and a tilt height range [a,b]. -/
structure Narrow (a b : ℝ) : Prop where
  lower : p.minAlt ≤ a
  le : a ≤ b
  upper : b ≤ p.maxAlt
  width : b - a ≤ p.r * p.u

def jump (b : ℝ) (i : ℕ) : ℕ :=
  ⌈(1 - p.age i) * b / p.u⌉₊

def offset (b : ℝ) (i : ℕ) : ℝ :=
  p.jump b i * p.u

namespace Narrow

variable {p} {a b : ℝ} (h : p.Narrow a b)
include h

theorem lower_pos : 0 < a := p.step_pos.trans_le (p.step_min.trans h.lower)

theorem jump_le (i) : p.jump b i ≤ p.mesh := by
  rw [jump, Nat.ceil_le, div_le_iff₀ p.pos, mesh_cast]
  have ha := p.age_zero.symm.trans_le (p.age_mono (Nat.zero_le i))
  exact (mul_le_of_le_one_left (h.lower_pos.le.trans h.le) (by linarith)).trans h.upper

theorem offset_max (i) : p.offset b i ≤ p.maxAlt := by
  rw [offset, maxAlt, ← mesh_cast]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.jump_le i)) p.pos.le

end Narrow

theorem le_offset (b i) : (1 - p.age i) * b ≤ p.offset b i :=
  (div_le_iff₀ p.pos).mp (Nat.le_ceil _)

namespace Narrow

variable {p} {a b : ℝ} (h : p.Narrow a b)
include h

theorem step_le_offset {i} (hi : i < p.active) : p.step ≤ p.offset b i := by
  have ha : p.γ ≤ 1 - p.age i := by linarith [p.age_active, p.age_mono hi.le]
  refine le_trans ?_ (p.le_offset b i)
  rw [← gamma_min]
  exact mul_le_mul ha (h.lower.trans h.le) (p.step_pos.le.trans p.step_min)
    (p.gamma_pos.le.trans ha)

theorem lower_reach {i} (hi : i < p.mesh) :
    p.offset b i - p.γ * p.step ≤ (1 - p.age (i+1)) * a := by
  obtain ⟨am, aM⟩ := p.age_mem hi.le
  have hw : (1 - p.age i) * (b - a) ≤ p.r * p.u :=
    (mul_le_of_le_one_left (sub_nonneg.mpr h.le) (by linarith)).trans h.width
  have gap : (p.age (i+1) - p.age i) * a ≤ p.u := by
    rw [← p.age_gap i]
    exact mul_le_mul_of_nonneg_left (h.le.trans h.upper)
      (sub_nonneg.mpr (p.age_mono (Nat.le_succ _)))
  have hur : p.offset b i ≤ (1 - p.age i) * b + p.u := by
    rw [offset, ← le_div_iff₀ p.pos, add_div, div_self p.pos.ne']
    exact (Nat.ceil_lt_add_one (div_nonneg
      (mul_nonneg (sub_nonneg.mpr aM) (h.lower_pos.le.trans h.le)) p.pos.le)).le
  have room : (p.r + 2) * p.u ≤ p.r ^ 2 * p.u :=
    mul_le_mul_of_nonneg_right (by nlinarith [p.large_r]) p.pos.le
  rw [gamma_step]
  linarith

end Narrow
end Dial
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

/-! ## Padded timetables -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

namespace Dial
variable (p : Dial)

/-- Upper bound on the full column displacement. -/
private def bank : ℝ := p.r * p.maxAlt

private theorem max_bank : p.maxAlt ≤ p.bank :=
  le_mul_of_one_le_left p.max_pos.le p.one_le

private theorem step_bank : p.step ≤ p.bank := p.step_max.trans p.max_bank

private theorem room : 5 * p.bank ≤ p.γ * p.thick := by
  have h : p.bank = p.r ^ 7 * p.u := by unfold bank maxAlt; ring
  have h' : p.thick = p.r * (p.r * p.bank) := by rw [thick, h]; ring
  rw [h', ← mul_assoc, gamma_r, one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith [p.large_r]) (p.step_pos.le.trans p.step_bank)

private def count (I : Zone) : ℕ := ⌊(I.size - 4 * p.bank) / p.step⌋₊

variable (I : Zone) (h : p.thick ≤ I.size)

private theorem slack_le :
    I.size - p.count I * p.step ≤ 5 * p.bank := by
  have h : (I.size - 4 * p.bank) / p.step < p.count I + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ p.step_pos] at h
  linarith [p.step_bank]

include h in
private theorem le_slack :
    4 * p.bank ≤ I.size - p.count I * p.step := by
  have gt := p.room.trans ((mul_le_of_le_one_left p.thick_pos.le p.gamma_lt.le).trans h)
  rw [le_sub_comm, ← le_div_iff₀ p.step_pos]
  exact Nat.floor_le (div_nonneg (by linarith [p.step_bank, p.step_pos]) p.step_pos.le)

variable (j : Fin p.pace.N)

private def left : ℝ := I.lo + p.bank + j.val * p.u

private theorem first : p.step ≤ p.left I j - I.lo := by
  unfold left
  linarith [p.step_bank, mul_nonneg (Nat.cast_nonneg j.val) p.pos.le]

include h in
private theorem last (i : ℝ) (hi : i ≤ p.count I) :
    p.left I j + i * p.step + p.maxAlt ≤ I.hi := by
  have hur : j.val * p.u ≤ p.bank := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) p.pos.le).trans ?_
    change ((p.R * p.mesh : ℕ) : ℝ) * p.u ≤ _
    rw [Nat.cast_mul, mesh_cast, ← r, bank, maxAlt, mul_assoc]
  have hs := p.le_slack I h
  unfold Zone.size at hs
  unfold left
  linarith [mul_le_mul_of_nonneg_right hi p.step_pos.le, p.max_bank, p.max_pos]

/-- Point at index 0 = lo. Indices 1 through count+1 carry ordinary
steps, beginning at `left`. From count+2 onward constant. -/
private def point (i : ℕ) : ℝ :=
  if i = 0 then I.lo else if i ≤ p.count I + 1 then p.left I j + (i - 1 : ℝ) * p.step else I.hi

private def gap (i : ℕ) : ℝ := p.point I j (i + 1) - p.point I j i

private theorem gap_first : p.gap I j 0 = p.left I j - I.lo := by simp [gap, point]

private theorem mid {i} (lo : i ≠ 0) (hi : i ≤ p.count I + 1) :
    p.point I j i = p.left I j + (i - 1 : ℝ) * p.step := by rw [point, ite_eq_right lo, ite_eq_left hi]

private theorem gap_mid {i} (lo : i ≠ 0) (hi : i ≤ p.count I) :
    p.gap I j i = p.step := by
  rw [gap, mid _ _ _ (by omega) (by omega), mid _ _ _ lo (by omega), Nat.cast_add, Nat.cast_one]
  ring

private theorem end_point {i} (lt : p.count I + 1 < i) : p.point I j i = I.hi := by
  rw [point, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem gap_last :
    p.gap I j (p.count I + 1) = I.hi - (p.left I j + p.count I * p.step) := by
  rw [gap, end_point _ _ _ (by omega), mid _ _ _ (by omega) le_rfl]
  simp

private theorem gap_tail {i} (lt : p.count I + 1 < i) : p.gap I j i = 0 := by
  rw [gap, end_point _ _ _ (by omega), end_point _ _ _ lt, sub_self]

include h

private theorem le_gap {i} (hi : i ≤ p.count I + 1) : p.step ≤ p.gap I j i := by
  by_cases z : i = 0
  · rw [z, gap_first]
    exact p.first I j
  rcases hi.eq_or_lt with e | lt
  · rw [e, gap_last]
    linarith [p.last I h j _ le_rfl, p.step_max]
  · exact (p.gap_mid I j z (by omega)).ge

private theorem mono : Monotone (p.point I j) := by
  refine monotone_nat_of_le_succ (fun i => sub_nonneg.mp ?_)
  change 0 ≤ p.gap I j i
  rcases le_or_gt i (p.count I + 1) with hi|hi
  · exact p.step_pos.le.trans (p.le_gap I h j hi)
  · rw [p.gap_tail I j hi]

private def tide (ok : p.thick ≤ I.size) {n : ℕ} (pad : p.count I + 1 ≤ n) :
    Tide p.pace I n where
  grid j := {
    pt i := p.point I j i.val
    start := by simp [point]
    finish := p.end_point I j (Nat.lt_succ_iff.mpr pad)
    mono := fun _ _ hi => p.mono I ok j hi }
  rim := Finset.univ.filter fun i => i.val = 0 ∨ p.count I < i.val
  loss j := by
    let a : Fin (n+1) := ⟨p.count I + 1, Nat.lt_succ_iff.mpr pad⟩
    have az : 0 ≠ a := fun e => Nat.zero_ne_add_one _ (congrArg Fin.val e)
    change (∑ i ∈ _, p.gap I j (i : Fin (n+1)).val) ≤ p.γ * _
    have hs : {0, a} ⊆ (Finset.univ.filter fun i : Fin (n+1) => i.val = 0 ∨ p.count I < i.val) := by
      intro i hi
      simp at hi
      rcases hi with rfl | rfl <;> simp [a]
    rw [← Finset.sum_subset hs, Finset.sum_pair az]
    · change p.gap _ _ 0 + p.gap _ _ (p.count I + 1) ≤ _
      refine le_trans (le_trans ?_ p.room) (mul_le_mul_of_nonneg_left ok p.gamma_pos.le)
      rw [gap_first, gap_last]
      have := p.slack_le I
      unfold Zone.size at this
      linarith
    · intro i hi hi'
      simp at hi hi'
      have lt := hi.resolve_left hi'.1
      have ne : i.val ≠ p.count I + 1 := fun e => hi'.2 (Fin.ext e)
      exact p.gap_tail I j (by omega)
  thin j i := by
    change p.gap I j i.val = 0 ∨ p.step ≤ p.gap I j i.val
    rcases le_or_gt i.val (p.count I + 1) with hi|hi
    · exact .inr (p.le_gap I ok j hi)
    · exact .inl (p.gap_tail I j hi)
  good j i hi := by
    simp at hi
    refine ⟨Grid.sub _ _, ?_, p.gap_mid I j (by simpa using hi.1) hi.2⟩
    change p.point I j (i.val + 1) + p.maxAlt ≤ I.hi
    rw [mid _ _ _ (by omega) (by omega)]
    apply p.last I ok j
    simpa using (Nat.cast_le (α := ℝ)).mpr hi.2
  translate j j' i hi d hd := by
    simp at hi
    have step k (hk : k ≠ 0) (hk' : k ≤ p.count I + 1) :
        p.point I j k + d * p.u = p.point I j' k := by
      rw [mid _ _ _ hk hk', mid _ _ _ hk hk', left, left, ← hd, Nat.cast_add]
      ring
    exact ⟨step i.val (by simpa using hi.1) (by omega), step (i.val+1) (by omega) (by omega)⟩


theorem timetable (q : Dial) (separation : q.thick ≤ p.step) :
    Timetable p.pace q.pace I := by
  let t := p.tide I h le_rfl
  let f j i := q.count ((t.grid j).layer i) + 1
  refine ⟨_, Finset.univ.sup (fun j => Finset.univ.sup (f j)), t, fun j i => ?_⟩
  have ok : q.thick ≤ ((t.grid j).layer i).size :=
    separation.trans (p.le_gap I h j (Nat.lt_succ_iff.mp i.isLt))
  exact ⟨ok, ⟨q.tide _ ok
    ((Finset.le_sup (f := f j) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun j => Finset.univ.sup (f j)) (Finset.mem_univ j)))⟩⟩

end Dial
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
