module

public import OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling.JointLaw
public import OAI.NumberTheory.Transcendence.VolumeComparison.Tint
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Depth


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling

open PeriodBounds ExactCosts EmbeddingLaw PriceSelection Puiseux
open MeasureTheory Filter
open scoped OAI.Analysis.Harmonic

variable {p : ℕ} [Fact p.Prime] {Req : Type}
variable {I J K : Type} [Field K]
variable {d : Day p Req} {n b : ℕ}

namespace Day

variable (d n b)

/-- Signal unit. -/
abbrev R : ℝ := signal d.k n

abbrev units : VolumeComparison.Level where
  k := d.k
  lam := tick b
  R := d.R n
  k_ge := d.two_le
  lam_pos := tick_pos b
  lam_le := tick_le_signal d.two_le n b

theorem R_pos : 0 < d.R n := (d.units n 0).R_pos

/-- Via the chosen extension, into the topological coefficient field at p. -/
abbrev ice : ℂ_[p] →+* d.fire.Top :=
  d.fire.down.symm.toRingHom.comp d.embed

/-- Roots in the topological field. -/
abbrev roots (z : J → ℂ) : J → d.fire.Top := d.fire.down.symm ∘ z

/-- A port for p-adic evaluation. -/
abbrev port (σ : K →+* ℂ_[p]) (z : J → ℂ) : Port J K d.fire :=
  ⟨d.ice.comp σ, d.roots z⟩

/-- Using the fixed common pool for p. -/
def frost (slot : ℕ) (power : ℕ+) (c : ℂ_[p]) : ℂ :=
  letI := d.nu
  d.embed c * d.pool.phase slot ^ (power:ℕ)

end Day

/-- Parameters for arguments at both places, including through all b.
Arch angles taken from the two dials. At p, W for boundary depths;
`freeze` is used in common calculations (including on seed variables).
Its values live in the chosen extension, coded on ℂ. -/
structure Route (J : Type) where
  e : J → ℕ+
  S : J → ℝ
  wind (b : ℕ) (θ ω : Dial) : J → Circle
  W (b : ℕ) : J → ℝ
  freeze (b : ℕ) : J → ℂ

inductive Lane
  | first
  | second
  | arc
deriving DecidableEq

namespace Lane

def Common (l : Lane) : Prop := l ≠ arc

/-- Default lane for negative terms in a call formula. -/
def seed : Lane → Lane
  | arc => first
  | l => l

theorem common_seed (l : Lane) : l.seed.Common := by
  cases l <;> simp [seed, Common]

theorem seed_eq (l : Lane) (h : l.Common) : l.seed = l := by
  cases l <;> simp [seed, Common] at *

@[simp] theorem seed_second_iff (l : Lane) : l.seed = second ↔ l = second := by
  cases l <;> simp [seed]

def factor (l : Lane) (d : Day p Req) (a : d.Level) : ℝ :=
  match l with
  | first => max 1 d.fog.D1 * a.val
  | second => max 1 d.fog.D2 * a.val
  | arc => 1

theorem factor_one_le (l : Lane) (d : Day p Req) (a : d.Level) : 1 ≤ l.factor d a := by
  cases l with
  | arc => exact le_rfl
  | first | second => exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (d.levels_one_le a)

end Lane

namespace Route

variable (r : Route J)

/-- Route on fewer variables. -/
abbrev restrict (φ : I → J) : Route I where
  e := r.e ∘ φ
  S := r.S ∘ φ
  wind b θ ω := r.wind b θ ω ∘ φ
  W b := r.W b ∘ φ
  freeze b := r.freeze b ∘ φ

abbrev tint (b : ℕ) (θ ω : Dial) : J → ℂ :=
  Puiseux.tint r.e r.S (r.wind b θ ω)

abbrev port (σ : K →+* ℂ) (b : ℕ) (θ ω : Dial) : Port J K .arch :=
  ⟨σ, r.tint b θ ω⟩

/-- Prescribed specialization uses the common generic phases. -/
def Ice (d : Day p Req) (b : ℕ) : Prop :=
  ∃ (slot : J ↪ ℕ) (power : J → ℕ+) (c : J → ℂ_[p]),
    (∀ j, ‖c j‖ = rad r.e (r.W b) j) ∧
    r.freeze b = fun j ↦ d.frost (slot j) (power j) (c j)

/-- Also matched radii with rounding. -/
structure Standard (d : Day p Req) (a : d.Level) (b : ℕ) : Prop where
  ice : r.Ice d b
  rounded : Rounded r.S a.val d.k (r.W b)

variable [Fintype J]

def Spins (b : ℕ) : Prop :=
  MeasurePreserving (Function.uncurry (r.wind b)) (dialLaw.prod dialLaw) (hue J)

variable [NumberField K]

/-- Global expenses in the chosen lane. -/
structure Cheap (d : Day p Req) (l : Lane) (a : d.Level) (n b : ℕ)
    (N ε : ℝ) (s : GrowthBudget K r.e) : Prop where
  positive : ∀ j, 0 < r.S j
  spins : r.Spins b
  standard : l.Common → r.Standard d a b
  pit : tick b * s.pit r.S ≤ d.R n * N
  tiny : l.factor d a * (1 / d.k + s.delta (tick b) (d.R n) r.S) ≤ ε

/-- Convergence, pole-cost and specialization requirements in a
fixed local evaluation at p. -/
structure Open (d : Day p Req) (a : d.Level) (n b : ℕ)
    (ε : ℝ) (s : GrowthBudget K r.e) (σ : K →+* ℂ_[p]) (z : J → ℂ) : Prop where
  inside : Inside r.e s.m (r.W b) (d.roots z)
  margin : ∃ u ≤ ε, Margin r.S a.val (r.W b) (s.h (prime p) σ) u
  bill :
    (a.val * tick b) * (s.b (prime p) σ + s.pit ((r.W b - matched r.S a.val)⁺))
      ≤ d.R n * ε

variable {r} {s : GrowthBudget K r.e} {l : Lane} {a : d.Level}
variable {σ : K →+* ℂ_[p]} {z : J → ℂ}
variable {N N' ε ε' : ℝ}

lemma Cheap.mono (h : r.Cheap d l a n b N ε s) (g : N ≤ N') (w : ε ≤ ε') :
    r.Cheap d l a n b N' ε' s :=
  { h with
    pit := h.pit.trans (mul_le_mul_of_nonneg_left g (d.R_pos n).le)
    tiny := h.tiny.trans w }

lemma Open.mono (h : r.Open d a n b ε s σ z) (w : ε ≤ ε') :
    r.Open d a n b ε' s σ z :=
  { h with
    margin := let ⟨u, hu, hm⟩ := h.margin; ⟨u, hu.trans w, hm⟩
    bill := h.bill.trans (mul_le_mul_of_nonneg_left w (d.R_pos n).le) }

end Route

/-- Prescribing together many year-long calculations can benefit from
a common chart — the available arithmetic data — with different operand
choices. We need budgets on seed variables alone (`seed`) and on all
variables (`full`); the latter covers both seed and final gates.
In common comparisons these can be identical. -/
structure Chart (d : Day p Req) where
  I : Type
  J : Type
  K : Type
  [seedFintype : Fintype I]
  [fullFintype : Fintype J]
  [field : Field K]
  [numberField : NumberField K]
  i : K →+* qbar
  L : ℕ
  a : d.Level
  φ : I ↪ J
  route : Route J
  seed (b : ℕ) : GrowthBudget K (route.e ∘ φ)
  full (b : ℕ) : GrowthBudget K route.e
  /-- Tests can ask for comparison at *all* these points.
  For common comparisons use the singleton with value `route.freeze b`. -/
  accept (b : ℕ) (x : d.Draw b) : Set (J → ℂ)

attribute [instance] Chart.seedFintype Chart.fullFintype Chart.field Chart.numberField

namespace Chart

variable (c : Chart d)

/-- Seed route. -/
abbrev small : Route c.I := c.route.restrict c.φ

abbrev arch (σ : Arch) (b : ℕ) (θ ω : Dial) : Port c.J c.K .arch :=
  c.route.port (σ.comp c.i) b θ ω

abbrev archSeed (σ : Arch) (b : ℕ) (θ ω : Dial) : Port c.I c.K .arch :=
  c.small.port (σ.comp c.i) b θ ω

abbrev frost (σ : Receive p) (z : c.J → ℂ) : Port c.J c.K d.fire :=
  d.port (σ.comp c.i) z

/-- For admissible z we will use z ∘ φ = small.freeze b. -/
abbrev frostSeed (σ : Receive p) (b : ℕ) : Port c.I c.K d.fire :=
  d.port (σ.comp c.i) (c.small.freeze b)

/-- Global: full and seed expenses. -/
structure Cheap (l : Lane) (n b : ℕ) (N ε : ℝ) : Prop where
  full : c.route.Cheap d l c.a n b N ε (c.full b)
  seed : c.small.Cheap d l.seed c.a n b N ε (c.seed b)

structure Valid (l : Lane) (n b : ℕ) (ε : ℝ) (σ : Receive p)
    (z : c.J → ℂ) : Prop where
  seed : z ∘ c.φ = c.small.freeze b
  common : l.Common → z = c.route.freeze b
  arc : l = .arc → c.route.Open d c.a n b ε (c.full b) (σ.comp c.i) z

/-- Local: agreement at substituted values and room in the arc specialization. -/
def Clear (l : Lane) (r : Req) (n b : ℕ) (ε : ℝ) (x : d.Draw b) : Prop :=
  ∀ z ∈ c.accept b x, c.Valid l n b ε (x.receiver r) z

variable {c} {l : Lane} {r : Req} {N N' ε ε' : ℝ}

lemma Cheap.mono (h : c.Cheap l n b N ε) (g : N ≤ N') (w : ε ≤ ε') :
    c.Cheap l n b N' ε' :=
  ⟨h.full.mono g w, h.seed.mono g w⟩

lemma Valid.mono {σ : Receive p} {z : c.J → ℂ}
    (h : c.Valid l n b ε σ z) (w : ε ≤ ε') :
    c.Valid l n b ε' σ z :=
  {h with arc := fun e ↦ (h.arc e).mono w}

lemma Clear.mono {x : d.Draw b}
    (h : c.Clear l r n b ε x) (w : ε ≤ ε') :
    c.Clear l r n b ε' x :=
  fun z hz ↦ (h z hz).mono w

end Chart

end OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling
