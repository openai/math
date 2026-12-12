module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspCost
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.DigitCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PriceLifting
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MeanSquareCosts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Packing
import Mathlib.Topology.MetricSpace.UniformConvergence


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open ThetaGates GateCosts SurfaceMetric SurfaceEnergy
open Filter Set
open scoped MatrixGroups UpperHalfPlane Topology NNReal

open scoped UniformConvergence in
lemma steady {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type*} [MetricSpace X] {I : Type*} {ψ : I → S → X}
    (holds : ∀ i, Hold (ψ i))
    (charts : ∀ (c : Tile S) (z : ℂ), z ∈ c.source →
      ∃ U ∈ 𝓝 z, ∃ L α : ℝ≥0, 0 < α ∧ ∀ i, HolderOnWith L α (ψ i ∘ c) U)
    (bd : ∃ L, ∀ i x y, dist (ψ i x) (ψ i y) ≤ L) : Steady ψ := by
  refine ⟨holds, charts, bd, fun m h => ?_⟩
  let := m.replaceTopology h
  intro tame
  obtain ⟨L, b⟩ := bd
  let f (x) : I →ᵤ X := UniformFun.ofFun (fun i => ψ i x)
  let : MetricSpace (range f) := EMetricSpace.toMetricSpace (by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
    have h : edist (f x) (f y) ≤ ENNReal.ofReal L := by
      apply UniformFun.edist_le.mpr
      intro i
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (b i x y)
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne)
  let g (x) : range f := ⟨f x, x, rfl⟩
  have bridge {d} (x y) :
      edist (g x) (g y) ≤ d ↔ ∀ i, edist (ψ i x) (ψ i y) ≤ d :=
    UniformFun.edist_le (f := f x) (g := f y)
  have q : Hold g := by
    intro c z hz
    obtain ⟨U,u,C,a,p,s⟩ := charts c z hz
    exact ⟨C,a,p,U,u, fun _ x _ y => (bridge ..).mpr fun i => s i _ x _ y⟩
  obtain ⟨C,a,p,s⟩ := tame.hold_iff.mp q
  exact ⟨C,a,p, fun i x y => (bridge ..).mp (s x y) i⟩

variable {l : ThetaGates.Level}

abbrev ratesExp (r : l.Rates) (z : ℂ) : l.F → ComplexGL l.Wire :=
  fun f => ComplexGL.wave (fun i => z * r.r f i)

def spokes (r : l.Rates) (U : ComplexGL l.Wire) (t : ℝ) : l.F → ComplexGL l.Wire :=
  (fun _ => U) * ratesExp r t

variable (l) in
def slack (F : ThermalInput) : ℝ := (1 + width l.F) * F.k

lemma slack_pos (F : ThermalInput) : 0 < slack l F := by
  have := width_nonneg l.F
  have := F.k_pos
  unfold slack
  positivity

private lemma budget (F : ThermalInput) (n : ℕ) :
    F.unit n ^ 2 * width l.F ≤ 2 * slack l F * (F.unit n ^ 2 / F.k) := by
  rw [slack, ← mul_assoc, mul_assoc, mul_div_cancel₀ _ F.k_pos.ne', mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [width_nonneg l.F]) (sq_nonneg _)

section

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ) (D : ℝ≥0)

local notation "P" => bar l F n 0 D
local notation "Q" => bar l F n 1 D
local notation "L" => slack l F

lemma tuned : Tuned Q := reader_tuned (by linarith [D.coe_nonneg]) le_rfl

lemma fixed (g : l.F → ComplexGL l.Wire) (h : ∀ f, ComplexGL.Uni (g f)) :
    travel g Q = Q :=
  tuned F n D _ (fun _ => h)

def mast (r : l.Rates) (U : ComplexGL l.Wire) (t : ℝ) := travel (spokes r U t) Q

variable [F.MatchedTemperature]

lemma rod [CuspPhaseLaws] (m : Comb l) (r : l.Rates) (U : ComplexGL l.Wire)
    (hu : ComplexGL.Uni U) (hp : travel (fun _ => U) P = P) :
    let y := mast F n D r U
    y 0 = Q ∧
    dist P (y L) ^ 2 - dist Q (y L) ^ 2 ≤
      2 * L * (F.unit n ^ 2 / F.k * 4001) ∧
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 200 * (F.unit n / F.k) ∧
      ∀ s t, dist (y s) (y t) = a * |s - t| := by
  obtain ⟨_, _, line, point, root, speed, _, _, _, cash⟩ := CuspPhaseLaws.cents F n m r D
  have hq := fixed (l := l) F n D (fun _ => U) (fun _ => hu)
  intro y
  have yo (t) : y t = travel (fun _ => U) (line t) := by
    unfold y
    rw [point, mast, spokes, travel_mul]
    unfold travel ratesExp
    rw [ComplexGL.block_wave]
    rfl
  refine ⟨by rw [yo, root, hq], ?_, line.speed, line.speed_nonneg, speed, fun s t => ?_⟩
  · rw [yo, ← hq, ← hp, dist_run, dist_run, ← root, line.dist_eq]
    have hL : 0 ≤ L := (slack_pos F).le
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hL]
    have bus0 : line.pos.bus Q = 0 := by
      simpa [root] using line.pos.bus_ray 0
    rw [bus0, sub_zero] at cash
    have d := line.pos.dist_sq_upper P (NNReal.mk L hL)
    rw [Line.pos_apply, Line.pos_apply, Line.pos_speed,
      NNReal.coe_zero, NNReal.coe_mk, root, bar_gap] at d
    linear_combination d + (2*L)*(le_of_abs_le cash) + budget (l := l) F n
  · rw [yo, yo, dist_run, line.dist_eq, Real.dist_eq, mul_comm]

end

def Bearing (H M : ℝ) : Prop :=
  ∀ [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    [F.MatchedTemperature] (n : ℕ) (D : ℝ≥0) {l : ThetaGates.Level} (b : ThetaGates.Frame) (w : l.Half)
    (τ : ℍ), inCore (H + 2) τ → ∀ (g : l.F → ComplexGL l.Wire),
    (∀ f, (g f).val = l.gate b w τ f) →
      dist (travel g (bar l F n 1 D)) (bar l F n 1 D) ≤ M * (F.unit n / F.k)

lemma error [Triad] [Gates] (H : ℝ) : ∃ M, 0 ≤ M ∧ Bearing H M := by
  obtain ⟨K, k, reduce⟩ := Triad.core_reduce (H + 2)
  obtain ⟨C, -, bd⟩ := Gates.compact K k
  refine ⟨√C * 2, by positivity, ?_⟩
  intro _ _ F _ _ _ n D l b w τ h g hg
  obtain ⟨γ, ok⟩ := reduce τ h
  have tab := (bd _ ok γ.val⁻¹ l b w).1
  rw [inv_smul_smul, ← funext hg] at tab
  rw [(tuned F n D).fare ThermalInput.MatchedTemperature.charge, mul_assoc, mul_comm √C]
  refine mul_le_mul (s2 F n) (Real.le_sqrt_of_sq_le ?_) (sd_nonneg _) ((s2 F n).trans' (by positivity))
  have sq := sd_sq_tab tab
  rw [sd_pitch_blocks] at sq
  exact sq

lemma spokes_cont (r : l.Rates) (U : ComplexGL l.Wire) : Continuous (spokes r U) := by
  refine continuous_const.mul (continuous_pi fun f => ?_)
  unfold ratesExp
  apply Units.continuous_iff.mpr
  simp only [Function.comp_def, ← ComplexGL.wave_neg, ComplexGL.wave_val, Pi.neg_apply]
  constructor <;> fun_prop

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (n : ℕ)

lemma reach (D : ℝ≥0) (r : l.Rates) (U : ComplexGL l.Wire) (H : ℝ) (τ : ℍ)
    (g h : l.F → ComplexGL l.Wire)
    (key : ∀ f, (h f).val = (g f).val * (U.val * Matrix.diagonal
      (fun i => Complex.exp ((-(τ : ℂ) * Complex.I - H) * r.r f i)))) :
    travel h (bar l F n 1 D) = travel g (mast F n D r U (τ.im - H)) := by
  let t := τ.im - H
  let z := -τ.re * Complex.I
  have split : -(τ : ℂ) * Complex.I - H = t + z := by
    apply Complex.ext <;> simp [t,z]
  have hh : h = g * (spokes r U t * ratesExp r z) := by
    funext f; apply Units.ext
    rw [key, split]
    simp only [spokes, ratesExp, Pi.mul_apply, Units.val_mul, ComplexGL.wave_val,
      mul_assoc, Matrix.diagonal_mul_diagonal, add_mul, Complex.exp_add]
  rw [hh, travel_mul, travel_mul, fixed]
  · rfl
  intro f
  exact ComplexGL.Uni.wave fun i => by simp [z]

lemma enclosure [F.MatchedTemperature] [Triad] {R : SurfaceMetric.LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r)
    (v : s.I → l.Rates) (U : s.I → ComplexGL l.Wire)
    (g : ℍ → l.F → ComplexGL l.Wire)
    (gc : Continuous g) (gi : ∀ τ τ', r.q τ = r.q τ' → g τ = g τ') (H : ℝ) :
    ∃ K, Keeps K ∧ (∃ t, Modest K t) ∧
    ∀ D, bar l F n 0 D ∈ K ∧ bar l F n 1 D ∈ K ∧
    (∀ i t, t ∈ Icc 0 (slack l F + 3) → mast F n D (v i) (U i) t ∈ K) ∧
    ∀ τ, inCore (H + 3) τ → travel (g τ)⁻¹ (bar l F n 1 D) ∈ K := by
  obtain ⟨L, lc, lo⟩ := Triad.core_lift R r (H+3)
  let K := insert 1 ((⋃ i, spokes (v i) (U i) '' Icc 0 (slack l F + 3)) ∪ (fun τ => (g τ)⁻¹) '' L)
  have kc : IsCompact K :=
    ((isCompact_iUnion fun i => isCompact_Icc.image (spokes_cont ..)).union
      (lc.image gc.inv)).insert _
  refine ⟨_, keeps_hull _, ⟨_, ((modest_readers 1).orbit kc).hull⟩, fun D => ?_⟩
  have h0 : bar l F n 0 D ∈ readers F n l.F l.Wire 1 :=
    ⟨-D, 0, 1, by simp, by simp, by simp, rfl⟩
  have h1 : bar l F n 1 D ∈ readers F n l.F l.Wire 1 :=
    ⟨-D, 1, 1, by linarith [D.coe_nonneg], by simp, by simp, rfl⟩
  refine ⟨subset_hull ⟨_, h0, _, mem_insert _ _, (travel_one _).symm⟩,
    subset_hull ⟨_, h1, _, mem_insert _ _, (travel_one _).symm⟩, fun i t ht =>
    subset_hull ⟨_, h1, _, Or.inr (Or.inl (mem_iUnion_of_mem i (mem_image_of_mem _ ht))), rfl⟩, ?_⟩
  intro τ h
  obtain ⟨z, hz, hz'⟩ := lo τ h
  rw [← gi _ _ hz']
  exact subset_hull ⟨_, h1, _, Or.inr (Or.inr (mem_image_of_mem _ hz)), rfl⟩

local notation "T" => Dome F.C F.Bin (F.page n l.GridCoordinate)

def rotor (g : l.F → ComplexGL l.Wire) : T ≃ᵢ T where
  toFun := travel g
  invFun := travel g⁻¹
  left_inv x := by rw [← travel_mul, inv_mul_cancel, travel_one]
  right_inv x := by rw [← travel_mul, mul_inv_cancel, travel_one]
  isometry_toFun := Isometry.of_dist_eq fun _ _ => dist_run ..

open CongruenceSubgroup
open scoped Real

def toll : ℝ := (Gamma 3).index * 4001
def levy (M : ℝ) : ℝ := (Gamma 3).index * ((M + 400)^2 * π^2 + 4 * 200^2)

omit [InterpolationSystem] [Digit] in
private lemma payment {R : SurfaceMetric.LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r) (u k M : ℝ)
    (hk : 0 < k) :
    let A := 200 * (u / k)
    let B := u^2 / k * 4001
    (((M * (u/k) + 2*A)^2 * π^2 + 4*A^2 + B) * ∑ i, (s.w i : ℝ)) ≤
    u^2 * Nat.card (deck r.b) * (toll / k + levy M / k^2) := by
  dsimp only
  have h : (∑ i, (s.w i : ℝ)) ≤ (Gamma 3).index * Nat.card (deck r.b) := by exact_mod_cast s.bound
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  exact le_of_eq (by unfold toll levy; ring)

lemma finish [Weld.{1}] [Triad] {R : SurfaceMetric.LevelThreeModel} {r : Roof R.p} {s : LevelThreeCuspData R r}
    {M H H' : ℝ} (hH : H ≤ H')
    {b : ThetaGates.Frame} {w : l.Half} (flat : CuspInputEstimates l F n)
    {g : ℍ → l.F → ComplexGL l.Wire}
    (raw : ∀ τ f, (g τ f).val = l.gate b w τ f)
    (job : CuspCorrectionData s (rotor F n ∘ g) (bar l F n 0) H'
      (200 * (F.unit n / F.k)) (M * (F.unit n / F.k)) (F.unit n ^ 2 / F.k * 4001)) :
    Ports F n r H toll (levy M) b l := by
  obtain ⟨ψ, ok, reg, bd, core, cost⟩ := Weld.weld job
  refine ⟨ψ, steady ok reg bd, ?_, fun D =>
    (cost D).trans (ENNReal.ofReal_le_ofReal (payment s _ _ _ F.k_pos))⟩
  intro D τ h w' g' raw'
  rw [core D τ (Triad.core_mono hH h)]
  have act := flat.routed b b w w' 1 (by simp) τ (g τ) g' (raw τ)
    (by simpa only [one_smul]) 0 D
  change run (F.mapG n (l.outMon b 1)) _ = _ at act
  rw [map_one, ← ride_perm, map_one, ride_one, run_id] at act
  exact act

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp
