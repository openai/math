module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiskComparison

/-! Uniformity across replicas and phase changes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation CAT Filter FourierGates VolumeComparison

def swirl (S : ℝ) (θ : Spin) := rim S (θ true)

lemma continuous_swirl (S : ℝ) : Continuous (swirl S) :=
  continuous_const.mul (continuous_subtype_val.comp (continuous_apply _))

lemma norm_swirl (S : ℝ) (θ : Spin) : ‖swirl S θ‖ = Real.exp (-S) := by
  simp [swirl, rim, Complex.norm_exp]

lemma swirl_mem {S : ℝ} (hS : 0 ≤ S) (θ : Spin) : swirl S θ ∈ specDom S :=
  specDom_circle hS (norm_swirl ..)

variable [Digit] [OriginalSpaceLaws]
    {k : ℝ} {c : GateScale k}
    {P : SeedTable} {Y : Type} [Alphabet Y] [AddCommGroup Y] {K : Type} [Field K]
    {M : ℕ → Reg ℕ}
    {ℓ : PrescribedBranch K} {σ : K →+* ℂ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}

variable (c ℓ σ g d q J t) in
def tone (n : ℕ) (θ : Spin) :=
  (job ℓ g d q J t n).faceA c.pod σ (fun _ => θ)

local notation "f" => tone c ℓ σ g d q J t

variable (c ℓ σ g d q J t) in
structure ScaledContinuity : Prop where
  continuous (n) : Continuous (f n)
  uniform {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > 0, ∀ θ θ' : Spin, dist θ θ' ≤ ρ →
    ∀ n, dist (f n θ) (f n θ') / uMac k n ≤ δ

namespace ScaledContinuity

variable [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {I : c.fuel.SynchronizedShift c.fuel.A} (h : ScaledContinuity c ℓ σ g d q J t)
    [Arena.Facts] {T : ℝ} {y : ℂ → c.fuel.A Y}
    (hy : DiskAt T (ℓ.S true) y) (hS : 0 ≤ ℓ.S true) (hJ : 0 ≤ J)
include h hy hS hJ

local notation "r" => fest I M
local notation "af" => Aface ℓ σ g d q J t I
local notation "z₁" => charge ℓ σ g d q J t I y

theorem continuous_charge (b : (r).Cast) : Continuous (z₁ b) := by
  have h₁ : Continuous (af b.n) :=
    (AuxiliaryCompletion.isometry_put c.fuel.Bin).continuous.comp (h.continuous _)
  exact (h₁.dist ((hy.target I hJ d M b).comp_continuous
    (continuous_swirl _) (swirl_mem hS))).div_const _

theorem close_charge (hk : 1 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > 0, ∀ᶠ b in I.season.L, ∀ θ θ', dist θ θ' ≤ ρ →
      z₁ b θ ≤ z₁ b θ' + δ := by
  obtain ⟨u,hu,h₁⟩ := h.uniform (half_pos hδ)
  obtain ⟨v,hv,h₂⟩ := hy.target_close I hJ d M hk
    (continuous_swirl _) (swirl_mem hS) (half_pos hδ)
  refine ⟨_, lt_min hu hv, ?_⟩
  filter_upwards [h₂] with b hb
  intro θ θ' hθ
  have hA : dist (af b.n θ) (af b.n θ') / uMac k b.n ≤ δ/2 := by
    erw [Aface, Aface, (AuxiliaryCompletion.isometry_put c.fuel.Bin).dist_eq]
    exact h₁ _ _ (le_min_iff.mp hθ).1 _
  refine (div_le_div_of_nonneg_right (dist_triangle4 _ (af b.n θ')
    ((r).target d J b (y (swirl (ℓ.S true) θ'))) _) (uMac_pos hk b.n).le).trans ?_
  rw [add_div, add_div]
  refine (add_le_add (add_le_add hA (le_refl (z₁ b θ')))
    (hb θ' θ (by rw [dist_comm]; exact (le_min_iff.mp hθ).2))).trans ?_
  exact le_of_eq (by ring)

end ScaledContinuity
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
