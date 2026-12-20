module

public import OAI.NumberTheory.RankCircuits.Harp.Rod
public import OAI.NumberTheory.RankCircuits.Igneous.Giant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq Igneous

open EC

/-- Tilt budget (k). -/
@[trop_unfold] abbrev tiltBudget := pencilWidth * ((Q 10000000)⁻¹ * hsqrt ((Q 10000000)⁻¹))

/-- Endpoint power for enforcing tilt. -/
theorem endmark : ∃ n : ℕˢ,
    tiltBudget * Q 1200 ≤ 2^n ∧ (2:ℝˢ)^n ≤ tiltBudget * Q 1200 * 2 := by
  have : 1 ≤ tiltBudget * Q 1200 := by trop
  generalize tiltBudget * Q 1200 = x at *
  standardize with this
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near this (by norm_num : (1:ℝ)<2)
  norm_num
  exact ⟨n+1, hi.le, by rw [pow_succ]; gcongr⟩

def tiltEnd : ℕˢ := endmark.choose

theorem tiltEnd_bounds :
    tiltBudget * Q 1200 ≤ 2^tiltEnd ∧ (2:ℝˢ)^tiltEnd ≤ tiltBudget * Q 1200 * 2 :=
  endmark.choose_spec

/-- Number of dyadic tilt checks, including exponent `2^tiltEnd`. -/
@[internal] def tiltLen : ℕˢ := tiltEnd + 1

@[scoped trop_trigger hnatCast] theorem tiltLen_bound :
    0 < (tiltLen : ℝˢ) ∧ (tiltLen : ℝˢ) ≺ U := by
  have h : (2 : ℝˢ)^tiltEnd < Q 1000000000 := by trop [tiltEnd_bounds]
  rw [Q_pow_two] at h
  have : 0 < (tiltLen : ℝˢ) ∧ (tiltLen : ℝˢ) ≤ Qbits 1000000000 := by
    unfold tiltLen
    standardize with h
    refine ⟨by positivity, ?_⟩
    norm_cast
    exact Nat.succ_le_of_lt (lt_of_not_ge (fun hlo =>
      h.not_ge (pow_le_pow_right₀ (by norm_num) hlo)))
  trop

abbrev Check := HFin tiltLen

@[internal] def checkPower (i : Check) : ℕˢ := 2 ^ hval i

theorem checkPower_bound (i) : (checkPower i : ℝˢ) ≤ tiltBudget * Q 1200 * 2 := by
  refine le_trans ?_ tiltEnd_bounds.2
  have : hval i ≤ tiltEnd := by
    have e : hval i < tiltLen := by standardize; exact i.isLt
    unfold tiltLen at e; standardize with e; exact Nat.le_of_lt_succ e
  standardize with this; norm_cast
  exact Nat.pow_le_pow_right (by decide) this

@[internal] def NoteTag : Obj := ★[C := Check](Bool ⊕ C)

/-- Letter alphabet for scores. -/
abbrev Note (E : Env) := Rod E ×ᵢ NoteTag

instance : HFinite NoteTag := by standardize; infer_instance

variable {E : Env}

@[internal] def probeNote (u : Rod E) (s : Hy Bool) : Note E := ★((u,.inl s))

@[internal] def tiltNote (u : Rod E) (i : Check) : Note E := ★((u,.inr i))

theorem note_cases (a : Note E) :
    (∃ u s, a = probeNote u s) ∨ (∃ u i, a = tiltNote u i) := by
  standardize
  rcases a with ⟨u, s|i⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

/-- Tolerance for a note (nonnegative, compare against target plus this). -/
@[internal] def offset (a : Note E) : ℝˢ :=
  ★[k := tiltBudget](Sum.elim (fun _ => 0) (fun i => ((2^i.val:ℕ):ℝ)/k) a.2)

@[simp] theorem offset_probe (u : Rod E) (s) : offset (probeNote u s) = 0 := by
  standardize; rfl

@[simp] theorem offset_tilt (u : Rod E) (i) :
    offset (tiltNote u i) = checkPower i / tiltBudget := by standardize; rfl

@[scoped trop_trigger offset]
theorem offset_size (a : Note E) : 0 ≤ offset a ∧ offset a ≼ Q 1200 := by
  rcases note_cases a with ⟨_,_,rfl⟩ | ⟨_,i,rfl⟩
  · rw [offset_probe]; trop
  rw [offset_tilt]; trop [checkPower_bound i]

end OAI.NumberTheory.RankCircuits.Harp
