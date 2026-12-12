module

public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Cost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Choice of mode count

For H = K √(log K), choose D so that λ D H tends to the prescribed tolerance η.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Calibration Presentation Filter Topology

variable (p : Plan)

def H (n : ℕ) : ℝ := p.K n * √(Real.log (p.K n))

def Modes (n : ℕ) (η : ℝ) (D : ℕ → ℕ+) : Prop :=
  Tendsto (fun b => p.t n b * (D b : ℝ) * H p n) cloud (𝓝 η)

/-- Register of modes at a fixed macro index. -/
abbrev modeReg (D : ℕ → ℕ+) : Reg ℕ := Reg.mkOf fun b => Fin (D b)

abbrev modeRack (D : ℕ → ℕ → ℕ+) : Rack := fun n => modeReg (D n)

abbrev mode2Rack (D : ℕ → ℕ → ℕ+) : Rack :=
  Rack.prod (fun _ => Reg.mkOf fun _ => Fin 2) (modeRack D)

theorem H_pos (n : ℕ) : 0 < H p n :=
  mul_pos (p.K_pos n) (Real.sqrt_pos.2 (p.log_K_pos n))

theorem H_grows : Tendsto (H p) p.U atTop :=
  p.K_grows.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp p.K_grows))

theorem H_ratio_grows : Tendsto (fun n => H p n / p.K n) p.U atTop :=
  (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp p.K_grows)).congr fun n =>
    (mul_div_cancel_left₀ _ (p.K_pos n).ne').symm

/-- Any positive scaled limit can be realized. -/
theorem exists_count (n : ℕ) {y : ℝ} (hy : 0 < y) :
    ∃ D : ℕ → ℕ+, Tendsto (fun b => p.t n b * (D b : ℝ)) cloud (𝓝 y) := by
  refine ⟨fun b => ⟨⌈y / p.t n b⌉₊, Nat.ceil_pos.2 (div_pos hy (p.t_pos n b))⟩, ?_⟩
  have hg : Tendsto (fun b => y / p.t n b) cloud atTop := by
    simp only [div_eq_mul_inv]
    apply Tendsto.const_mul_atTop hy
    exact tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨p.t_small n, .of_forall (p.t_pos n)⟩)
  have h := (tendsto_nat_ceil_div_atTop.comp hg).mul_const y
  rw [one_mul] at h
  refine h.congr fun b => ?_
  change (⌈y / p.t n b⌉₊ : ℝ) / (y / p.t n b) * y = _
  rw [div_div_eq_mul_div, div_mul_cancel₀ _ hy.ne', mul_comm]
  rfl

theorem exists_modes (n : ℕ) {η : ℝ} (hη : 0 < η) : ∃ D, Modes p n η D := by
  obtain ⟨D,hD⟩ := exists_count p n (div_pos hη (H_pos p n))
  exact ⟨D, by simpa only [Modes, div_mul_cancel₀ _ (H_pos p n).ne'] using hD.mul_const (H p n)⟩

variable {p} {η : ℝ}

theorem Modes.lim {n D} (h : Modes p n η D) :
    Tendsto (fun b => p.t n b * (D b : ℝ)) cloud (𝓝 (η / H p n)) := by
  unfold Modes at h
  simpa only [mul_div_cancel_right₀ _ (H_pos p n).ne'] using h.div_const (H p n)

/-- Sparsity cost direct (even the dimension in place of log dimension
would already be controlled for the size test). -/
theorem sized_modeRack {D : ℕ → ℕ → ℕ+} (h : ∀ᶠ n in p.U, Modes p n η (D n)) :
    p.Sized (modeRack D) := by
  refine ⟨1, ?_⟩
  filter_upwards [h] with n hn
  have h' := (p.t_small n).mul hn.lim |>.mul_const (p.K n ^ 2)
  rw [zero_mul, zero_mul] at h'
  filter_upwards [h'.eventually (ge_mem_nhds zero_lt_one)] with b hb
  have eq : (modeRack D).dim n b = (D n b : ℝ) :=
    congrArg (Nat.cast : ℕ → ℝ) (Fintype.card_fin _)
  apply le_trans (mul_le_mul_of_nonneg_left (Real.log_le_self ((modeRack D).dim_pos n b).le)
    (by positivity))
  rw [eq, sq (p.t ..), mul_right_comm, mul_assoc (p.t ..) (p.t ..)]
  exact hb

theorem sized_mode2Rack {D : ℕ → ℕ → ℕ+} (h : ∀ᶠ n in p.U, Modes p n η (D n)) :
    p.Sized (mode2Rack D) := by
  refine Plan.Sized.prod ?_ (sized_modeRack h)
  exact Plan.Fits.const (p := p) (Fintype.card (Fin 2))

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
