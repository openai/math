module
public import OAI.NumberTheory.RankCircuits.Igneous.Job
public import OAI.NumberTheory.RankCircuits.Igneous.Rack

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA Growth ScaleSeq

namespace Rack

variable {E : EC.Env}
variable (r : Rack) (u : EC.Job E)

/-- Step exponent. Clamp so all relevant products fit by construction. -/
def stride := if 12 * r.levels * r.width^8 ≤ u.k then r.width^8 else 0

def step := E.ℓ ^ (r.stride u)

def cut (i : r.Level) := (r.step u) ^ (12 * i.val)

def height (i : r.Level) := u.k - 12 * i.val * r.stride u

def side (i : r.Level) := E.ℓ ^ r.height u i

theorem stride_le : 12 * r.levels * r.stride u ≤ u.k := by
  unfold stride
  split
  · assumption
  · simp

theorem stride_le' (i : r.Level) : 12 * i.val * r.stride u ≤ u.k :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ i.isLt.le)).trans (r.stride_le u)

theorem cut_pow (i : r.Level) : r.cut u i = E.ℓ ^ (12 * i.val * r.stride u) := by
  rw [cut, step, ← pow_mul, mul_comm]

theorem side_cut (i : r.Level) : r.side u i * r.cut u i = u.d := by
  rw [side, height, cut_pow, ← pow_add, Nat.sub_add_cancel (r.stride_le' u i)]
  rfl

instance : NeZero (r.step u) := ⟨(pow_pos E.ell.prop.pos _).ne'⟩
instance (i : r.Level) : NeZero (r.side u i) := ⟨(pow_pos E.ell.prop.pos _).ne'⟩
instance (i : r.Level) : NeZero (r.cut u i) := by unfold cut; infer_instance

end Rack

variable (E : EC.Env)

@[internal] def strideN : ℕˢ :=
  ★[r := rack, u := job E](r.stride u)

@[internal] def stride : ℝˢ := strideN E

@[scoped trop_trigger NSA.hnatCast] theorem stride_cast :
    (strideN E : ℝˢ) = stride E := rfl

@[internal] def stepN : ℕˢ :=
  ★[r := rack, u := job E](r.step u)

@[internal] def step : ℝˢ := stepN E

@[scoped trop_trigger NSA.hnatCast] theorem step_cast :
    (stepN E : ℝˢ) = step E := rfl

@[internal] def cutN (i : Level) : ℕˢ :=
  ★[r := rack, u := job E](r.cut u i)

@[internal] def cut (i : Level) : ℝˢ := cutN E i

@[scoped trop_trigger NSA.hnatCast] theorem cut_cast (i : Level) :
    (cutN E i : ℝˢ) = cut E i := rfl

@[internal] def sideN (i : Level) : ℕˢ :=
  ★[r := rack, u := job E](r.side u i)

@[internal] def side (i : Level) : ℝˢ := sideN E i

@[scoped trop_trigger NSA.hnatCast] theorem side_cast (i : Level) :
    (sideN E i : ℝˢ) = side E i := rfl

@[internal] def heightN (i : Level) : ℕˢ :=
  ★[r := rack, u := job E](r.height u i)

@[internal] def height (i : Level) : ℝˢ := heightN E i

@[scoped trop_trigger NSA.hnatCast] theorem height_cast (i : Level) :
    (heightN E i : ℝˢ) = height E i := rfl

@[internal] def level (i : Level) : ℝˢ := hval i

theorem strideN_eq : strideN E = widthCount ^ 8 := by
  have h :
      12 * (levelCount : ℝˢ) * (widthCount : ℝˢ)^8 ≤ (depthN E : ℝˢ) := by trop
  standardize with h
  exact ite_eq_left (by exact_mod_cast h)

@[scoped trop_trigger stride] theorem stride_eq : stride E = W ^ 8 := by
  rw [← stride_cast, strideN_eq, ← widthCount_cast]
  standardize; norm_cast

theorem side_cut (i : Level) : side E i * cut E i = master E := by
  standardize; exact_mod_cast Rack.side_cut ..

@[scoped trop_trigger level] theorem level_range (i : Level) :
    0 ≤ level i ∧ level i < J := by
  rw [← levelCount_cast]
  standardize
  exact ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr i.isLt⟩

@[scoped trop_trigger height] theorem height_eq (i : Level) :
    height E i = J ^ 8 - 12 * level i * stride E := by
  rw [← depthN_cast E]
  standardize
  rw [Rack.height, Nat.cast_sub (Rack.stride_le' ..)]
  norm_cast

@[scoped trop_trigger hlog] theorem log_step :
    hlog (step E) = stride E * primeLog E := by
  standardize
  simp [Rack.step, Real.log_pow]

@[scoped trop_trigger step] theorem step_size :
    0 < step E ∧ 1 ≺ₐ[expU 8190] step E ∧ 1 ≺ₐ[step E] expU 8192 := by
  have p : 0 < step E := by standardize; exact Nat.cast_pos.mpr (NeZero.pos _)
  refine ⟨p, log_gap_lt (by trop) p ?_ ?_ ?_, log_gap_lt p (by trop) ?_ ?_ ?_⟩ <;>
    simp only [log_step, log_expU, Nat.reduceAdd] <;> trop

@[scoped trop_trigger hlog] theorem log_cut (i : Level) :
    hlog (cut E i) = 12 * level i * hlog (step E) := by
  standardize
  simp [Rack.cut, Real.log_pow]

@[scoped trop_trigger hlog] theorem log_side (i : Level) :
    hlog (side E i) = height E i * primeLog E := by
  standardize
  simp [Rack.side, Real.log_pow]

@[scoped trop_trigger cut] theorem cut_size (i : Level) :
    1 ≤ cut E i ∧ 1 ≺ₐ[cut E i] expJ 1 := by
  have p : 1 ≤ cut E i := by
    standardize
    exact_mod_cast (Nat.succ_le_of_lt (NeZero.pos _))
  refine ⟨p, log_gap_lt (by trop) (by trop) ?_ ?_ ?_⟩ <;> rw [log_expJ] <;>
    simp only [Nat.reduceAdd] <;> trop

@[scoped trop_trigger side] theorem side_eq (i : Level) :
    side E i = master E / cut E i :=
  (eq_div_iff (by trop)).mpr (side_cut ..)

example (i : Level) : 1 ≺ₐ[S] side E i := by trop
example : 1 ≺ₐ[step E] master E := by trop
example (i : Level) : 0 < side E i := by trop

end OAI.NumberTheory.RankCircuits.Igneous
