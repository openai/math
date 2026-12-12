module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lane
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationTest
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FilteredBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition

/-!
# Balance

Freezing a through-index double. Quantitative internal target for
archimedean calibration in *Arithmetic estimates* H/K (outside TR).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

open Filter _root_.Topology OAI.NumberTheory.Transcendence.Schanuel Circuit Equiv Arena
open scoped Alphabet

section

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
  {X Y : Type} [Alphabet X] [Alphabet Y]

def Rigid (r : F.SynchronizedShift F.A) (ε δ : ℝ) {η : ℝ} (g : AverageRule F η X Y) (v : r.G (X × Y)) : Prop :=
  ∀ᶠ c : r.Listener in r.season.L, ∀ u : RectangleSpace F η X Y c.n ⇝ RectangleSpace F η X Y c.n,
    (∀ᶠ i in F.b.U, u.mat i = (g c.n i).val) →
    dist (hallO F.C _) (run u (hallO F.C _)) ≤ δ * uMac F.k c.n →
    Frozen c v u ε

def lead {X Y : Type} (σ : Perm X) : Perm (X × Y) :=
  (σ.prodCongr (.refl Y)).symm

def Balance (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (T : Therm) (L : ℕ) (D R ε δ η : ℝ) : Prop :=
  ∀ {X Y} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y],
  width X ≤ R * Real.log F.k → width Y ≤ R * Real.log F.k →
  ∀ J, 0 ≤ J → J ≤ R →
  ∀ (x : F.A (X × Y)), Caps T.l T.u x →
  ∀ (loops : Bool → LoopOperators F η X Y),
  (∀ rev, Trail (Lane F η T D (δ*η)) L x x (loops rev)) →
  ∀ (σ : Perm X) (g : AverageRule F η X Y),
    (∀ n, ∀ᶠ i in F.b.U, g n i = render σ (fun rev => loops rev n i)) →
    ∀ r : F.SynchronizedShift F.A, Rigid r ε δ g (run (lead σ) (debut r.G T J x))

end

def BalanceClaim : Prop :=
  ∀ [Digit] [OriginalSpaceLaws] (T : Therm) (L : ℕ) (D R : ℝ),
  ∃ rate : ℝ → ℝ, Tendsto rate atTop (𝓝 0) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop,
      ∀ (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature], F.k = k →
      ∀ η, 0 < η → η ≤ δ → rate k ≤ δ*η → Balance F T L D R ε δ η

variable [Digit] [OriginalSpaceLaws] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {X Y : Type} [Alphabet X] [Alphabet Y]

theorem Rigid.chime {r : F.SynchronizedShift F.A} {ε δ η} {g : AverageRule F η X Y} {v : r.G (X × Y)}
    (rig : Rigid r (ε/5) δ g v) (he : 0 < ε) (hk : 1 < F.k)
    {x : r.G X} {y : r.G Y} (dv : dist v (x ⊠ y) ≤ ε/5 * √(Real.log F.k))
    (profile : |dist x (r.G.tile X 0) - dist y (r.G.tile Y 0)| ≤ ε/2 * √(Real.log F.k))
    {a : ∀ n, Hall F.C (F.page n Y)}
    (plays : r.season.Rings y (fun c => AuxiliaryCompletion.put F.Bin (a c.n))) :
    CalibrationTest r ε δ g x a := by
  have lt := profile.trans_lt (mul_lt_mul_of_pos_right (show ε/2 < ε by linarith)
    (Real.sqrt_pos.mpr (Real.log_pos hk)))
  have h := r.jointEstimate
  have lim := ((h.distance (r.season.rings_act x) (h.zero X)).sub
    (h.distance plays (h.zero Y))).abs
  filter_upwards [rig, lim.eventually (ge_mem_nhds lt), frozen_move h hk (r.season.rings_act x)
    plays (by positivity : 0 < ε/5) dv] with c fix p move
  constructor
  · rw [F.mac_unit, mul_comm (F.unit _), ← mul_assoc, ← div_le_iff₀ (F.unit_pos _),
      ← abs_of_pos (F.unit_pos _), ← abs_div, sub_div,
      ← AuxiliaryCompletion.dist_put F.Bin (hallO _ _), AuxiliaryCompletion.put_hallO, dist_comm _ (AuxiliaryCompletion.put ..)]
    exact p
  intro u eq base
  simpa only [show 5 * (ε/5) = ε by ring] using move u (fix u eq base)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
