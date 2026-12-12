module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ReplicaUniformity
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ScaledPrice
import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.RepresentativeTests

/-! Shading the specializing disk: finish disc statement from the pre-clip
comparison, given a disk realization in bounded strip.
Modified by via GriddleNearby; comparisons and mean
consolidated there (credits also there). -/

@[expose] public noncomputable section
open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation CAT ShiftedLattice Filter FourierGates VolumeComparison
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [Alphabet Y] [AddCommGroup Y]

def Shade {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (I : F.SynchronizedShift F.A) (J S L ξ : ℝ) (y : ℂ → F.A Y) : Prop :=
  ∀ᶠ b in I.season.L, ∃ f : ℂ → AuxiliaryCompletion F.C F.Bin (F.page b.n Y),
    WHolo f (specDom S) ∧
    (∃ z, ∀ s ∈ specDom S, Strip (f s) z (L * signal F.k b.n)) ∧
    (∀ s ∈ specDom S, dist (b.act (thaw I.G J (y s))).val (f s) / uMac F.k b.n ≤ ξ)

variable {P : SeedTable} {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] {ℓ : PrescribedBranch K} {σ : K →+* ℂ} {M : ℕ → Reg ℕ}
    {g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K)}
    {d : SeedPreparation P Y} {q : Probe Y} {J t : ℝ}
    {I : c.fuel.SynchronizedShift c.fuel.A}

local notation "r" => fest I M

variable {y : ℂ → c.fuel.A Y} {T L C' ε δ : ℝ}
local notation "S" => ℓ.S true
local notation "av" => Aface ℓ σ g d q J t I
local notation "dv" => Dface ℓ σ g d q J t I
local notation "x₀" => charge ℓ σ g d q J t I y

theorem shines_of_shade
    (hS : 0 ≤ S) (hk : 1 < k) (ht : 0 ≤ t) (hJ : 0 ≤ J)
    (inner : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) → s ∈ specDom S)
    (hy : DiskAt T S y)
    (near : ∀ s : ℂ, ‖s‖ ≤ Real.exp (-C' * k) →
      dist (y s) (y 0) ≤ (ε/16)*√(Real.log k))
    (h : ScaledContinuity c ℓ σ g d q J t)
    (sh : Shade I J S L (ε/4) y)
    (he : 0 < ε) {ζ : ℝ} (small : ζ ≤ ε/4) (hz : ζ ≤ δ)
    (hp : ∀ᶠ b in I.season.L, Excess (hue Bool) (x₀ b) (ε/2) ζ) :
    ∀ᶠ b in I.season.L, Shines ℓ σ g d q J t I y L C' ε δ b := by
  have a : 0 < ε/4 := by positivity
  have cp := (heated I M).center_via d q
    (q.dist_topper I.G hJ (hy.caps _ (specDom_zero _)) ht)
  filter_upwards [sh, hp, (Metric.tendsto_nhds.mp cp) _ a,
    hy.target_uniform I hJ d M hk a] with b hs hb cp hg
  obtain ⟨f,w,⟨z,zs⟩,A⟩ := hs
  let x s := (r).target d J b (y s)
  let v s := (r).adorn d b.n (f s)
  have cv : WHolo v (specDom S) := adorn_wholo I d M w
  have E (s) (hs : s ∈ specDom S) : dist (x s) (v s) / uMac k b.n ≤ ε/4 := by
    unfold x v
    rw [RecoveryOrders.target, RecoveryOrders.dist_adorn]
    exact A s hs
  have m := uMac_pos hk b.n
  let : Mask.Full (show Mask (Safe c.pod.b.arch) from c.fuel.Bin) :=
    (show Mask.Full c.fuel.Bin from inferInstance)
  refine ⟨hb.mono (fun _ => le_rfl) le_rfl hz, h.continuous_charge hy hS hJ b, v, cv,
    ⟨_, fun _ hs => adorn_strip I d M (zs _ hs)⟩, h.continuous _, ?_, ?_, ?_⟩
  · have ca : Continuous (av b.n) :=
      (AuxiliaryCompletion.isometry_put c.fuel.Bin).continuous.comp (h.continuous _)
    apply (Job.rms_iff hk he.le).mp
    have cw : Continuous (fun θ => v (swirl S θ)) :=
      cv.continuousOn.comp_continuous (continuous_swirl _) (swirl_mem hS)
    exact (Job.rms_le_nearby (x := fun θ => x (swirl S θ))
      ca m he.le small hb isometry_id cw (fun _ => E _ (swirl_mem hS _))).2
  · intro s hs
    exact Job.shade_chain (v s) (v 0) _ _ m (hg _ (inner s hs) _ (specDom_zero _))
      ((div_le_iff₀ (Real.sqrt_pos.mpr (Real.log_pos hk))).mpr (near s hs))
      (E _ (inner s hs)) (E _ (specDom_zero _)) he
  · refine Job.shade_center_compare (x 0) (v 0) (dv b.n 1) m ?_ (E _ (specDom_zero _))
    rw [Dface_eq, ← Real.dist_eq]
    exact cp

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
