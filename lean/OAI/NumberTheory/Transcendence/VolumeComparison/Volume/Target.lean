module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Sector
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Expenditure
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.Base

/-!
# The cold target of a volume comparison

As in *p-adic Schanuel* §8, Eq. comparison-target. We also give zero
defaults in case of no rows.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Puiseux Tensor PeriodBounds.ExactCosts Filter Topology

variable {M : PortLayout} {Y : Finset ℝ} {Q C J K F : Type} [Field K] [Field F]
variable (T : Test M Y Q C J K)
variable [Fintype Q] [Fintype C] [Nonempty C] [Fintype J]
variable (B : ConicProfile F) (i : K →+* F) (e : J → ℕ+) (lam : ℝ) (S : J → ℝ)

def prize (h : ℝ) (l : ℕ) (a : J → ℤ) (ν : C → ℤ) : ℝ :=
  (B.log (((bands M Y C).scene (Side.east.hub h) (Q × M.port)).pow l)
      (i ∘ T.sector l a ν)
    + T.toll ν - lam * depth e S a) / l
  - h * Real.log (Fintype.card (Q × M.port))

def prizes (h : ℝ) (l : ℕ) : Set ℝ :=
  {r | ∃ a ν, T.sector l a ν ≠ 0 ∧ T.prize B i e lam S h l a ν = r}

/-- E at hub h, power l (>0). -/
def peak (h : ℝ) (l : ℕ) : ℝ := sSup (T.prizes B i e lam S h l)

/-- E at hub h, power-limsup. -/
def tide (h : ℝ) : ℝ := limsup (T.peak B i e lam S h) atTop

/-- E∞. The outer limsup will also be a limit. -/
def target : ℝ := limsup (T.tide B i e lam S) atTop

structure Floats (d : Level) (N : ℝ) (S : J → ℝ) : Prop where
  maximum [Nonempty Q] (h : ℝ) (hh : d.R ≤ h) (l : ℕ) (hl : 0 < l) :
    IsGreatest (T.prizes B i e d.lam S h l) (T.peak B i e d.lam S h l)
  peak_bdd (h : ℝ) (hh : d.R ≤ h) :
    ∀ᶠ l in atTop, |T.peak B i e d.lam S h l| ≤ invoice N * d.R
  limit : Tendsto (T.tide B i e d.lam S) atTop (𝓝 (T.target B i e d.lam S))
  bound : |T.target B i e d.lam S| ≤ invoice N * d.R

theorem peak_empty [IsEmpty Q] (h : ℝ) {l : ℕ} (hl : 0 < l) :
    T.peak B i e lam S h l = 0 := by
  unfold peak
  have : T.prizes B i e lam S h l = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨a,ν,ne,-⟩
    exact ne (funext fun x => isEmptyElim (x ⟨0,hl⟩).1.1)
  simp [this]

theorem tide_empty [IsEmpty Q] (h : ℝ) : T.tide B i e lam S h = 0 :=
  (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono (fun _ hl =>
    (peak_empty T B i e lam S h hl).symm))).limsup_eq

theorem target_empty [IsEmpty Q] : T.target B i e lam S = 0 := by
  simp [target,funext (tide_empty T B i e lam S)]

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
