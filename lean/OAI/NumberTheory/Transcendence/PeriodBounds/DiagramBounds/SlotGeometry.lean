module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.DiskClipping
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.CompiledOrders
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.MeshCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.RecoveryBounds

/-!
Final geometry step for a task at one scale.
Inputs disk, gates, song, clearances and slot estimates for its plan.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation CAT ShiftedLattice Filter FourierGates VolumeComparison Seating Arena SeedCompilation
open scoped Alphabet Topology

variable [Digit] [OriginalSpaceLaws] [Arena.Facts]
    {Y : Type} [Alphabet Y] [AddCommGroup Y]
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {k : ℝ} {c : GateScale k}
    [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    {K : Type} [Field K] (ℓ : PrescribedBranch K) (σ : K →+* ℂ) {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation (p.inputsOf ι) (Fleet Bool K))
    (I : c.fuel.SynchronizedShift c.fuel.A)
    (song : Spin → BlockStates ι R c.fuel.A)
    (J T : ℝ)

local notation "r" => fest I M

def slotFee (t : unitInterval) (z : B × Fin N) (b : (r).Cast) (θ : Spin) :=
  TorchScene.fee c.fuel b.n ((r).modeSafe b.n)
    (duetRack (ι z.1) (p.bin z).r).partition J (J+T)
    (b.act (thaw I.G J (p.light ι z (song θ)))).val
    (act ℓ σ g I θ b.n z) t / uMac k b.n

variable {ℓ σ g I song J T}
    {v : Invoice ι N} {A ε L C' δ : ℝ} {s : SeedCompilation.Stage} {a : SeedCompilation.Room}
    {m : SampleProduct ι R Y} {q : Probe Y} {t : ℝ}

local notation "S" => ℓ.S true
local notation "d" => v.order k m p

theorem curtain
    (w : Issued v T J A ε s a)
    (he : 0 < ε) (hJ : 0 ≤ J) (hT : 0 ≤ T) (ht : 0 ≤ t) (hS : 0 ≤ S)
    (ready : Ready k m p)
    (inner : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-C' * k) → z ∈ specDom S)
    (h : ScaledContinuity c ℓ σ g d q J t)
    (hc : ∀ θ, Clear s k m.src (song θ))
    {τ : ℝ}
    (tip : ∀ z, Tip I.season.L (slotFee ℓ σ g I song J T a.t z) (a.t * A) τ)
    (tiny : s.factor * Fintype.card (B × Fin N) * τ ≤ min δ (ε/4))
    {y : ℂ → c.fuel.A Y}
    (disk : DiskAt T S y)
    (circle : ∀ θ, dist (y (swirl S θ)) (m.sample T (song θ)) ≤ ε/16 * √(Real.log k))
    (near : ∀ z : ℂ, ‖z‖ ≤ Real.exp (-C' * k) →
      dist (y z) (y 0) ≤ ε/16 * √(Real.log k))
    (sh : Shade I J S L (ε/4) y) :
    ∀ᶠ b in I.season.L, Shines ℓ σ g d q J t I y L C' ε δ b := by
  have hk : 1 < k := lt_of_lt_of_le (by norm_num) c.large
  refine shines_of_shade hS hk ht hJ inner disk near h sh he
    (min_le_right ..) (min_le_left ..) ?_
  refine mesh_run he s.factor_pos.le
    (h.close_charge disk hS hJ hk (by positivity))
    ?_ tip w.covers tiny
  intro θ
  obtain rfl := w.hT
  obtain rfl := w.hJ
  have wh : s.ε + dist (m.sample s.T (song θ)) (y (swirl S θ)) / √(Real.log k) < ε/4 := by
    rw [w.prec, dist_comm]
    exact lt_of_le_of_lt (add_le_add le_rfl ((div_le_iff₀
      (Real.sqrt_pos.mpr (Real.log_pos hk))).mpr (circle θ))) (by linarith)
  have e := Ordered.after (heated I M) (w.secure ready) hk hT hJ (hc θ)
    ((r).lit ι p (act ℓ σ g I θ) Fact.out
      (heated I M) hJ hT a.t (song θ))
    (disk.caps _ (swirl_mem hS θ)) wh
  filter_upwards [e] with b hb
  rw [charge, Aface_eq]
  exact hb

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
