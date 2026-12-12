module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Probability
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.PadicPhases
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.AngleLaw
public import OAI.NumberTheory.Transcendence.VolumeComparison.Clock
public import OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts.ArithmeticData
public import OAI.NumberTheory.Transcendence.LocalEstimates.SamplingBound.TiltedLaw

/-!
# Joint sampling and the order of choices (*p-adic Schanuel* §8)

The ensemble (JointLaw) exposes the sampling law and the quantifiers in
"with high probability." The apparatus will let us talk about ex ante and
ex post choices and apply simultaneous-selection results modularly (including
combining countably many families of tests).

The underlying local samplers heat over the algebraic closure, with the base
distribution Places; the mark law can tilt the embedding marginals. We allow
some couplings for generality (ordinary product coupling will do). At
each scale we have:

1. A fog (incl. candidate/marking indexing) and an archimedean tilt.
2. One roof (cold price, sheets): kept for *all* charges.
3. A pool of generic phases for use at p, held fixed through b and n.
4. Embeddings coupled after choosing the candidate. Then temperatures drawn
   by any coupling of the conditional thermal laws. Only then do we sample
   angles (independent of these choices).

The precision of actual row estimates, budgets, etc. is *not* part of the
ensemble; forecasts state such successes under **joint** sampling. We use
outer probability of failure; no measurability assumptions needed of
ex post choices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling

open PeriodBounds ExactCosts EmbeddingLaw PriceSelection
open MeasureTheory ProbabilityTheory
open Filter Topology
open scoped OAI.Analysis.Harmonic ENNReal

abbrev Arch := qbar →+* ℂ
abbrev Receive (p : ℕ) [Fact p.Prime] := qbar →+* ℂ_[p]
abbrev Assignment (p : ℕ) [Fact p.Prime] (Req : Type) :=
  Arch × (Req → Receive p)

abbrev prime (p : ℕ) [Fact p.Prime] : RPlace := some ⟨p, Fact.out⟩

/-- To use candidate spaces without fixing instances on them. -/
structure Marker (J : Type) where
  get : J

instance {J : Type} : MeasurableSpace (Marker J) := ⊤

/-- Prior data at **one scale**, held fixed through the cloud and replica indices. -/
structure Day (p : ℕ) [Fact p.Prime] (Req : Type) where
  k : ℝ
  two_le : 2 ≤ k
  levels : Set ℝ
  [level_count : Countable levels]
  level (a : ℝ) : a ∈ levels → a ∈ Set.Icc 1 k
  roof : Roof qbar Set.univ
  fog : LocalEstimates.SamplingBound.TiltedLaw (shower ℂ_[p]) Req
  arch : Measure Arch
  arch_prob : IsProbabilityMeasure arch
  dArch : ℝ
  dArch_pos : 0 < dArch
  arch_le : arch ≤ ENNReal.ofReal dArch • shower ℂ
  goodArch : Set Arch
  ae_arch : ∀ᵐ σ ∂arch, σ ∈ goodArch
  /-- A finer filter may be used for *probability* hypotheses only. -/
  cloud : Filter ℕ
  cloud_ne : cloud.NeBot
  cloud_le : cloud ≤ atTop
  nu : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup
  pool : @Fountain p _ nu

attribute [instance] Day.arch_prob Day.cloud_ne Day.level_count

variable {p : ℕ} [Fact p.Prime] {Req : Type}

namespace Day

variable (d : Day p Req)

lemma k_pos : 0 < d.k := lt_of_lt_of_le (by norm_num) d.two_le

abbrev Level := {a : ℝ // a ∈ d.levels}

lemma levels_one_le (a : d.Level) : 1 ≤ a.val := (d.level _ a.2).1
lemma levels_le (a : d.Level) : a.val ≤ d.k := (d.level _ a.2).2
lemma levels_pos (a : d.Level) : 0 < a.val := lt_of_lt_of_le zero_lt_one (d.levels_one_le a)

lemma frost_charge_pos (a : d.Level) (b : ℕ) : 0 < a.val * tick b :=
  mul_pos (d.levels_pos a) (tick_pos b)

abbrev Mark := Marker d.fog.J × Assignment p Req
abbrev Frame := Dial × d.Mark
abbrev Temp (b : ℕ) :=
  Warm none (tick b) × (∀ a : d.Level, Req → Warm (prime p) (a.val * tick b))

abbrev Draw (b : ℕ) := (d.Frame × d.Temp b) × Dial

abbrev archLaw (b : ℕ) : Kernel Arch (Warm none (tick b)) :=
  (d.roof.sheet (tick b) (tick_pos b)).law none trivial

abbrev frostLaw (b : ℕ) (a : d.Level) : Kernel (Receive p) (Warm (prime p) (a.val * tick b)) :=
  (d.roof.sheet (a.val * tick b) (d.frost_charge_pos a b)).law (prime p) trivial

instance (b) : IsMarkovKernel (d.archLaw b) := Sheet.markov _ _ _
instance (b a) : IsMarkovKernel (d.frostLaw b a) := Sheet.markov _ _ _

abbrev fire : ValuationType :=
  letI := d.nu
  .frost .full

abbrev embed : ℂ_[p] →+* ℂ :=
  letI := d.nu
  d.pool.deluge.ι

lemma norm_embed (z) : d.fire.v (d.embed z) = ‖z‖ :=
  letI := d.nu
  d.pool.deluge.norm_const _

variable {d} {b : ℕ}

abbrev Mark.candidate (x : d.Mark) := x.1.get
abbrev Mark.σ (x : d.Mark) := x.2.1
abbrev Mark.receiver (x : d.Mark) := x.2.2

def Mark.Good (x : d.Mark) : Prop :=
  x.σ ∈ d.goodArch ∧ ∀ r, x.receiver r ∈ d.fog.good x.candidate r

abbrev Frame.θ (x : d.Frame) := x.1
abbrev Frame.mark (x : d.Frame) := x.2
abbrev Frame.candidate (x : d.Frame) := x.mark.candidate
abbrev Frame.σ (x : d.Frame) := x.mark.σ
abbrev Frame.receiver (x : d.Frame) := x.mark.receiver

abbrev Draw.frame (x : d.Draw b) := x.1.1
abbrev Draw.mark (x : d.Draw b) := x.frame.mark
abbrev Draw.temp (x : d.Draw b) := x.1.2
abbrev Draw.candidate (x : d.Draw b) := x.frame.candidate
abbrev Draw.σ (x : d.Draw b) := x.frame.σ
abbrev Draw.receiver (x : d.Draw b) := x.frame.receiver
abbrev Draw.θ (x : d.Draw b) := x.frame.θ
abbrev Draw.ω (x : d.Draw b) := x.2

abbrev Temp.archPrice (t : d.Temp b) := t.1
abbrev Temp.frostBase (t : d.Temp b) := t.2
abbrev Temp.frostPrice (t : d.Temp b) (a : d.Level) (r : Req) :
    d.fire.Price (a.val * tick b) :=
  letI := d.nu
  d.pool.deluge.lift.up (t.frostBase a r)

abbrev Draw.archPrice (x : d.Draw b) := x.temp.archPrice
abbrev Draw.frostBase (x : d.Draw b) := x.temp.frostBase
abbrev Draw.frostPrice (x : d.Draw b) := x.temp.frostPrice

/-- Belongs to support locally given the embedding. -/
def Temp.Good (t : d.Temp b) (x : d.Mark) : Prop :=
  t.archPrice ∈ (d.archLaw b x.σ).support ∧
  ∀ a r, t.frostBase a r ∈ (d.frostLaw b a (x.receiver r)).support

end Day

/-- Joint sampler at one scale. No ex post choices. -/
structure JointLaw (p : ℕ) [Fact p.Prime] (Req : Type) extends Day p Req where
  cup (j : fog.J) : Measure (Assignment p Req)
  cupProb (j) : IsProbabilityMeasure (cup j)
  cupArch (j) : MeasurePreserving Prod.fst (cup j) arch
  cupFrost (j r) : MeasurePreserving (fun x ↦ x.2 r) (cup j) (fog.μ j r)
  warm (b : ℕ) : Kernel toDay.Mark (toDay.Temp b)
  markov (b) : IsMarkovKernel (warm b)
  warmArch (b x) :
    MeasurePreserving Prod.fst (warm b x) (toDay.archLaw b x.σ)
  warmFrost (b x a r) :
    MeasurePreserving (fun t ↦ t.2 a r) (warm b x) (toDay.frostLaw b a (x.receiver r))

attribute [instance] JointLaw.cupProb JointLaw.markov

/-- Uniform mixture. -/
def mix {J X : Type*} [Fintype J] [MeasurableSpace X] (μ : J → Measure X) :=
  (Fintype.card J : ℝ≥0∞)⁻¹ • (∑ j, μ j)

instance {J X : Type*} [Fintype J] [Nonempty J] [MeasurableSpace X] (μ : J → Measure X)
    [∀ j, IsProbabilityMeasure (μ j)] : IsProbabilityMeasure (mix μ) := by
  constructor
  simp only [mix, Measure.smul_apply, Measure.finsetSum_apply, measure_univ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by simp)

namespace JointLaw

variable (w : JointLaw p Req)

def markAt (j : w.fog.J) : Measure w.Mark :=
  (Measure.dirac (Marker.mk j)).prod (w.cup j)

def markLaw := mix w.markAt

def frameLaw : Measure w.Frame := dialLaw.prod w.markLaw

def heat (b : ℕ) : Kernel w.Frame (w.Temp b) :=
  (w.warm b).comap Prod.snd measurable_snd

/-- Candidate (uniform), assignments via cup; then dependent warm prices.
Also includes two independent dials (transport, private); transport is drawn
up front but does *not* inform the cup/warm choices. -/
def law (b : ℕ) : Measure (w.Draw b) :=
  (w.frameLaw ⊗ₘ w.heat b).prod dialLaw

instance (j) : IsProbabilityMeasure (w.markAt j) := by unfold markAt; infer_instance
instance : IsProbabilityMeasure w.markLaw := by unfold markLaw; infer_instance
instance : IsProbabilityMeasure w.frameLaw := by unfold frameLaw; infer_instance
instance (b) : IsMarkovKernel (w.heat b) := by unfold heat; infer_instance
instance (b) : IsProbabilityMeasure (w.law b) := by unfold law; infer_instance

end JointLaw

abbrev Year (p : ℕ) [Fact p.Prime] (Req : Type) := ℕ → JointLaw p Req
abbrev Almanac (p : ℕ) [Fact p.Prime] (Req : Type) := ℕ → Year p Req

/-- Replicas exponent n; cloud index b; predicate of actual joint draw. -/
abbrev Day.Event (d : Day p Req) := ∀ (_ b : ℕ), d.Draw b → Prop
abbrev Year.Event (Y : Year p Req) := ∀ t, (Y t).Event
abbrev Almanac.Event (A : Almanac p Req) := ∀ m, (A m).Event

def Year.Grows (Y : Year p Req) : Prop :=
  Tendsto (fun t ↦ (Y t).k) atTop atTop

def Almanac.Grows (A : Almanac p Req) : Prop :=
  ∀ m, (A m).Grows

/-- Standard asymptotics (not needed for selection per se). -/
structure Year.Normal (Y : Year p Req) : Prop where
  grows : Y.Grows
  arch : ∃ C, ∀ᶠ t in atTop, (Y t).dArch ≤ C
  fog : Tendsto (fun t ↦ (Y t).fog.δ) atTop (𝓝 0)

def Almanac.Normal (A : Almanac p Req) : Prop :=
  ∀ m, (A m).Normal

theorem Almanac.Normal.grows {A : Almanac p Req} (h : A.Normal) : A.Grows :=
  fun m ↦ (h m).grows

/-- High probability, first taking the cloud limit, then uniformly over
replicas, success tending to 1 with scale. -/
def Year.Forecast (Y : Year p Req) (P : Y.Event) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, ∀ n, ∀ᶠ b in (Y t).cloud,
    HP ((Y t).law b) ε (P t n b)

def Almanac.Forecast (A : Almanac p Req) (P : A.Event) : Prop :=
  ∀ m, (A m).Forecast (P m)

/-- Diagonal tolerance. -/
def tol (m : ℕ) : ℝ := (m + 2 : ℝ)⁻¹

theorem tol_pos (m : ℕ) : 0 < tol m := by unfold tol; positivity

theorem tol_lt (m : ℕ) : tol m < 1 := inv_lt_one_of_one_lt₀ (by
  linarith only [Nat.cast_nonneg (α := ℝ) m])

theorem tendsto_tol : Tendsto tol atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

/-- Data for a selected successful stage. GHZ conditions layered separately.
We needn't refine the *probability-testing* filter, only atTop. -/
structure Snapshot (d : Day p Req) (τ : ℝ) where
  frame : d.Frame
  good : frame.mark.Good
  U : Ultrafilter ℕ
  tends : (U : Filter ℕ) ≤ atTop
  temp : ∀ b, d.Temp b
  supported (b) : (temp b).Good frame.mark
  approved : Set ℕ
  unbounded : ∃ᶠ n in atTop, n ∈ approved
  ok (n b : ℕ) : Set Dial
  meas (n b) : MeasurableSet (ok n b)
  large (n b) : HP dialLaw τ (· ∈ ok n b)

namespace Snapshot

variable {d : Day p Req} {τ : ℝ} (s : Snapshot d τ)

abbrev draw (b : ℕ) (ω : Dial) : d.Draw b :=
  ((s.frame, s.temp b), ω)

def Rides (P : d.Event) : Prop :=
  ∀ n ∈ s.approved, ∀ᶠ b in s.U, ∀ ω ∈ s.ok n b, P n b (s.draw b ω)

end Snapshot

/-- Burner convenient also outside JointSampling. -/
abbrev dayBurn (U : Ultrafilter ℕ) (h : (U : Filter ℕ) ≤ atTop) : ChargeScale ℕ where
  toPace := ⟨U, tick, tick_pos, tick_tendsto.mono_left h⟩
  step := tick
  step_pos := tick_pos
  step_le _ := le_rfl
  t := tick
  t_pos := tick_pos
  t_le _ := le_rfl
  bounded := ⟨1, fun b ↦ (one_mul (tick b)).symm.le⟩

namespace Snapshot

variable {d : Day p Req} {τ : ℝ} (s : Snapshot d τ)

abbrev archBurn := dayBurn s.U s.tends

abbrev frostBurn (a : d.Level) : ChargeScale ℕ where
  U := s.U
  eps b := a.val * tick b
  eps_pos := d.frost_charge_pos a
  eps_zero := by simpa using (tick_tendsto.mono_left s.tends).const_mul a.val
  step := tick
  step_pos := tick_pos
  step_le b := le_mul_of_one_le_left (tick_pos b).le (d.levels_one_le a)
  t b := a.val * tick b
  t_pos := d.frost_charge_pos a
  t_le _ := le_rfl
  bounded := ⟨a.val, fun _ ↦ le_rfl⟩

abbrev arch :=
  PriceSystem.arch s.archBurn (fun _ ↦ .east) (fun b ↦ (s.temp b).archPrice)

abbrev frost (a : d.Level) (r : Req) :=
  letI := d.nu
  PriceSystem.frost (s.frostBurn a) .full (fun _ ↦ .east) (fun b ↦ (s.temp b).frostPrice a r)

end Snapshot

/-! ## Canonical independent coupling -/

section

variable {X : Type*} [MeasurableSpace X] {I : Type*}
  {Y : I → Type*} [∀ i, MeasurableSpace (Y i)] (κ : ∀ i, Kernel X (Y i))
  [∀ i, IsMarkovKernel (κ i)]

/-- Product kernel, using Mathlib's measurability test on a π-system
(as in `MeasureTheory.Constructions.Cylinders` for this π-system setup). -/
def piKernel : Kernel X (∀ i, Y i) where
  toFun x := Measure.infinitePi (fun i ↦ κ i x)
  measurable' := by
    refine .measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_squareCylinders.symm (isPiSystem_squareCylinders
        (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet) (by simp)) ?_
    rintro _ ⟨I,s,hs,rfl⟩
    simp only [Measure.infinitePi_pi _ (s := I) (t := s) (fun i _ ↦ hs i trivial)]
    exact Finset.measurable_fun_prod _ fun i _ ↦ Kernel.measurable_coe _ (hs i trivial)

instance : IsMarkovKernel (piKernel κ) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))⟩

end

namespace Day

variable (d : Day p Req)

def warmProduct (b : ℕ) : Kernel d.Mark (d.Temp b) :=
  (d.archLaw b).comap Mark.σ measurable_snd.fst ×ₖ
  piKernel (fun a ↦ piKernel fun r ↦ (d.frostLaw b a).comap (fun x ↦ x.receiver r)
    ((measurable_pi_apply r).comp measurable_snd.snd))

lemma warmProduct_apply (b) (x : d.Mark) :
    d.warmProduct b x = (d.archLaw b x.σ).prod (Measure.infinitePi fun a ↦ Measure.infinitePi fun r ↦
      d.frostLaw b a (x.receiver r)) := by
  rw [warmProduct, Kernel.prod_apply]
  rfl

/-- Canonical JointLaw, coupling independently given prior marks. -/
def independent : JointLaw p Req where
  toDay := d
  cup j := d.arch.prod (Measure.infinitePi (d.fog.μ j))
  cupProb j := by infer_instance
  cupArch _ := measurePreserving_fst
  cupFrost j r := (measurePreserving_eval_infinitePi (d.fog.μ j) r).comp measurePreserving_snd
  warm := d.warmProduct
  markov b := by unfold warmProduct; infer_instance
  warmArch b x := by
    rw [warmProduct_apply]
    exact measurePreserving_fst
  warmFrost b x a r := by
    rw [warmProduct_apply]
    let f (a) (r) := d.frostLaw b a (x.receiver r)
    exact (measurePreserving_eval_infinitePi (f a) r).comp
      ((measurePreserving_eval_infinitePi (fun a ↦ Measure.infinitePi (f a)) a).comp measurePreserving_snd)

end Day

end OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling
