module

public import OAI.NumberTheory.RankCircuits.Igneous.Numbers
public import OAI.NumberTheory.RankCircuits.Cash.NSA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp


open NSA Growth ScaleSeq Igneous

def bits : ℕˢ := Qbits 800

@[trop_unfold] def mesh : ℝˢ := W / Q 800

/-- Vertical scaling. -/
@[trop_unfold] def gain : ℝˢ := U ^ 512

/-- Smoothing length. -/
@[trop_unfold] def span : ℝˢ := U ^ 944

/-- Mixing fraction in each step of smoothing. -/
@[trop_unfold] def blend : ℝˢ := mesh / span

@[trop_unfold] def cutoff : ℝˢ := U ^ 952

def steps : ℕˢ := hnfloor (cutoff / mesh)

theorem mesh_pos : 0 < mesh := by trop
theorem gain_pos : 0 < gain := by trop
theorem gain_sq : gain ^ 2 = W := (pow_mul ..).symm

theorem blend_pos : 0 < blend := by trop
theorem blend_lt : blend < 1 := by trop
theorem mix_span : blend * span = mesh :=
  div_mul_cancel₀ _ (by trop)

theorem bits_size : (2:ℝˢ) ^ bits = Q 800 :=
  (Q_pow_two 800).symm

theorem mesh_exact : (2:ℝˢ) ^ bits * mesh = W := by
  rw [bits_size, mul_comm]
  exact div_mul_cancel₀ _ (by trop)

def bias : Hy (Set.Icc (0:ℝ) 1) :=
  ★[b := blend, p := blend_pos, q := blend_lt](⟨b,p.le,q.le⟩)

theorem bias_val : ★[b:=bias](b.val) = blend := by
  unfold bias; standardize; rfl


theorem bits_bound : (bits:ℝˢ) < U := by
  unfold bits; trop

@[trop_trigger NSA.hnatCast]
theorem steps_time :
    (steps : ℝˢ) * mesh ≤ cutoff ∧ cutoff < steps * mesh + mesh := by
  have a := mesh_pos
  have b : 0 ≤ cutoff := by trop
  unfold steps
  constructor <;> cash

theorem steps_pos : 0 < steps := by
  have : (0:ℝˢ) < steps := by trop
  cash

/-- Geometric loss over almost all steps beats tree-depth budget. -/
theorem attenuation :
    (1-blend) ^ (steps-1) ≺ₐ[Q 1000] 1 := by
  have p := blend_lt
  have v : 0 ≤ (1-blend) ^ (steps-1) := by
    standardize with p; positivity
  have e : U ^ 4 ≤ ((steps-1 : ℕˢ):ℝˢ) * blend := by
    have : ((steps-1 : ℕˢ):ℝˢ) = steps - 1 := by cash [steps_pos]
    trop
  have k : (1-blend) ^ (steps-1) ≤ (expU 3)⁻¹ := by
    change _ ≤ (hexp (U ^ 4))⁻¹
    standardize with p e
    rw [sub_eq_neg_add]
    refine (pow_le_pow_left₀ ?_ (Real.add_one_le_exp _) _).trans ?_
    · cash
    · rw [← Real.exp_nat_mul, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by cash)
  trop

end OAI.NumberTheory.RankCircuits.Ramp
