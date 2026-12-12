module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.FamilyTaylor
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Modes
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricUnits
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.AffineHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.DiskInterpolation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric SurfaceEnergy SurfaceEnergy.JetCost Filter _root_.Topology TopologicalSpace
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT

variable (F : ThermalInput)

/-- Width regime (no dyadicity needed here). -/
def Tuned (η : ℝ) (n : ℕ) (d : F.ι → ℕ+) : Prop :=
  ∀ᶠ i in F.b.U, lambda n (F.B i) * (d i) ∈
    Set.Icc (η * √(Real.log F.k)) (2 * η * √(Real.log F.k))

abbrev beats (η : ℝ) (n : ℕ) (i : F.ι) : ℕ+ :=
  ⟨tones F.k η n (F.B i), tones_pos ..⟩

abbrev waters := F.b.env F.side F.price

/-- Limit of λ times mode count, in a form using pre-replication width. -/
def reach (n : ℕ) (d : F.ι → ℕ+) : ℝ :=
  widthOf (waters F).thermalScale d / (√2)^n

structure InBand (η : ℝ) (n : ℕ) (d : F.ι → ℕ+) : Prop where
  pos : 0 < reach F n d
  tends : Tendsto (fun i => lambda n (F.B i) * (d i)) F.b.U (𝓝 (reach F n d))
  mem : reach F n d ∈ Set.Icc (η * √(Real.log F.k)) (2 * η * √(Real.log F.k))

/-- Energy term for hole cost J and λD equal to w, all raw. -/
def stake (J w : ℝ) := J / (2 * Real.pi * w)

/-- Translation overhead for width w at k, raw. (M/8 leaves slack.) -/
def changeFee (M k w : ℝ) := (M / 8) * k * w

structure Thrift (M k η w : ℝ) : Prop where
  stake_bound {J E : ℝ} : 0 ≤ E → J ≤ E * k * Real.log k →
    stake J w / signal k 0 ≤ E / η
  stake_nonneg {J : ℝ} : 0 ≤ J → 0 ≤ stake J w
  change_nonneg : 0 ≤ changeFee M k w
  change_bound : changeFee M k w / signal k 0 ≤ (M / 4) * η
  excess {u : ℝ} (hu : 0 ≤ u) (J : ℝ) :
    stake (J+u) w - stake J w ≤ u / w ∧
    u / w / signal k 0 ≤ u / (η * k * Real.log k) ∧
    (u ≤ η * Real.log k → u / w / signal k 0 ≤ 1 / k)
  tradeoff {w' J : ℝ} : w ≤ w' → 0 ≤ J →
    stake J w' ≤ stake J w ∧ changeFee M k w ≤ changeFee M k w'

/-- Leak ℓ (per register dimension per mode), cost t (degree-normalized),
both in cloud units before replica normalization. -/
structure Receipt (M k η : ℝ) (n : ℕ) (w ℓ t : ℝ) : Prop where
  nonneg : 0 ≤ ℓ
  actual : ℓ / (√2)^n ≤ stake (t / 2^n) w + changeFee M k w
  raw {J : ℝ} : t / 2^n ≤ J → ℓ / (√2)^n ≤ stake J w + changeFee M k w
  fee : 0 ≤ t
  thrifty : Thrift M k η w
  signal_bound {E : ℝ} : 0 ≤ E → t / 2^n ≤ E * k * Real.log k →
    ℓ / signal k n ≤ E / η + (M / 4) * η
  use {δ : ℝ} : η ≤ δ → t ≤ 2^n * (δ * η * (k * Real.log k)) →
    ℓ ≤ M * δ * uMac k n

open scoped Kronecker

section
variable {F} [InterpolationSystem]
variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}

abbrev Labels (X : Safe F.C.mood) (r : Roof p) :=
  deck r.b → ∀ i, Equiv.Perm (X i)

abbrev Joint (X : Safe F.C.mood) (d : F.ι → ℕ+) :=
  X.post ◇ pmodes (waters F).thermalScale d

variable {X : Safe F.C.mood} {d : F.ι → ℕ+}

abbrev Bridge (X : Safe F.C.mood) (d : F.ι → ℕ+) := TransferMatrix X.post d d


abbrev tow (x : LocusState (waters F) X.post) (d : F.ι → ℕ+) :=
  pack (X := LocusState (waters F)) x (sOrigin (waters F) (pmodes (waters F).thermalScale d))

abbrev hands {r : Roof p} (ρ : Labels X r) (γ : deck r.b) : X.post ⇝ X.post :=
  MatrixIso.perm (ρ γ)

/-- Conditions on leakage and energy, quantified over hosted experiments.
The last variant also includes an arbitrary passive register in the experiment. -/
structure Tallied (r : Roof p) (x y : r.T) (l : ℝ) (ρ : Labels X r)
    (A : Bridge X d) (good : ℝ → ℝ → Prop) : Prop where
  easy : Easy (Joint X d) (Joint X d) A
  bound {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
      {loc : Y → LocusState (waters F) X.post} (host : Hosted loc)
      {a b : LocusState (waters F) X.post} (ha : Ample a) (hb : Ample b)
      {f g : deck r.b → Y}
      (hf : ∀ γ, loc (f γ) = run (X := LocusState (waters F)) (hands ρ γ) a) (hg : ∀ γ, loc (g γ) = run (X := LocusState (waters F)) (hands ρ γ) b) :
    good (sLeak (tow a d) (tow b d) A) (r.tab x y l f g)
  aid {Z} {Y : Type 1} [MetricSpace Y] [WSpace Y] [Space Y] [CompleteSpace Y]
      {loc : Y → LocusState (waters F) (X.post ◇ Z)} (host : Hosted loc)
      {a b : LocusState (waters F) (X.post ◇ Z)} (ha : Ample a) (hb : Ample b)
      {f g : deck r.b → Y}
      (hf : ∀ γ, loc (f γ) = run (X := LocusState (waters F)) (hands ρ γ ⨷ idG) a)
      (hg : ∀ γ, loc (g γ) = run (X := LocusState (waters F)) (hands ρ γ ⨷ idG) b) :
    good (sLeak (showModes a d) (showModes b d) (fun i => A i ⊗ₖ 1))
      (r.tab x y l f g)

structure Scale (F : ThermalInput) : Prop where
  k : 1 < F.k
  charge : F.b.t = F.b.step

structure Refund (C D M : ℝ) : Prop where
  pay {F : ThermalInput} (s : Scale F) {η : ℝ} (he : 0 < η)
      {n d} (hd : Tuned F η n d)
      {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
      (cof : (Ω : Set ℂ)ᶜ.Finite)
      {r : Roof p} {x y : r.T}
      (edge : Edges Ω (r.b x) (r.b y) C F.k)
      (tw : Twins Ω (r.b x) (r.b y) (-D*F.k))
      {t : ℕ} (ht : 0 < t) (small : (t : ℝ) ≤ C)
      {X : Safe F.C.mood} {ρ : Labels X r}
      {A : Bridge X d}
      (h : Written F.C.mood X r x y (fun i => d i) t ρ A) :
    Tallied r x y (-D*F.k) ρ A (Receipt M F.k η n (reach F n d))

end

class Rebate : Prop where
  refund [InterpolationSystem] (C D : ℝ) : ∃ M : ℝ, 0 < M ∧ Refund C D M
  beats_tuned {F : ThermalInput} (s : Scale F) {η : ℝ} (he : 0 < η) (n : ℕ) :
    Tuned F η n (beats F η n)
  width {F : ThermalInput} (s : Scale F) {η : ℝ} (he : 0 < η)
      {n d} (hd : Tuned F η n d) : InBand F η n d
  slow {I : Type} {F : Filter I} {k E : I → ℝ} (hk : Tendsto k F atTop)
      (he : Tendsto E F (𝓝 0)) :
    ∃ η : I → ℝ, (∀ i, η i ∈ Set.Ioc 0 1) ∧ Tendsto η F (𝓝 0) ∧
      Tendsto (fun i => E i / η i) F (𝓝 0)
  dies {I : Type} {F : Filter I} {E η : I → ℝ} (hη : Tendsto η F (𝓝 0))
      (hr : Tendsto (fun i => E i / η i) F (𝓝 0))
      (M ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ {k w ℓ t : ℝ} {n : ℕ}, 1 < k →
      t / 2^n ≤ E i * k * Real.log k → Receipt M k (η i) n w ℓ t →
      |ℓ / signal k n| < ε

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
