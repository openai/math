module

public import OAI.NumberTheory.RankCircuits.Config.Syntax
public import OAI.NumberTheory.RankCircuits.GWidth
public import OAI.NumberTheory.RankCircuits.Place

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Config

open NumberField

/-- Which cost. -/
inductive Flavor (K : Type) [Field K] where
  | cold
  | fin (v : FinPlace K)
  | arch (σ : Arch K)

variable {K : Type} [Field K]

/-- Nonarchimedean (cold or finite). -/
inductive Flavor.NA : Flavor K → Prop where
  | cold : NA .cold
  | fin {v} : NA (.fin v)

/-- A bound for arch excesses, additive in sensors.
`fee` depends only on band and read function. -/
structure Fees (K : Type) [Field K] where
  fee {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (b : Band) (x : α → 𝓞 K) : 0 ≤ fee b x

def Fees.total {S : Scene} {α : Type} [Finite α] [Nonempty α] (f : Fees K)
    (x : Config S K α) : ℝ :=
  (x.sensors.map (fun z => f.fee z.band z.read)).sum

/-- Exponential-law expectation with rate a. -/
def expAvg (a : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), a * Real.exp (-a*x) * g x


open Filter

section Cluster
variable {α B I : Type} [Fintype I]

/-- Sensor cluster (and behind record at −s). -/
def cluster (S : Scene) (b : I → Band) (z : I → α → 𝓞 K) (s : ℝ) : Config S K α :=
  record 0 id + record (S.core (-s)) id + ∑ i, mask (b i) (z i) 0 s

def Gauge (g : ℝ → ℝ) : Prop :=
  ContinuousOn g (Set.Ici 0) ∧ ∃ C : ℝ, ∀ x ≥ 0, |g x| ≤ C*(1+x)

/-- Arch cluster certificate. -/
structure Cert (b : I → Band) (z : I → α → 𝓞 K)
    (u : α → B) (σ : Arch K) (d : ℝ) where
  reach : ℝ
  theta : ℝ
  g : I → ℝ → ℝ
  h : I → ℝ → ℝ
  gauge_g (i) : Gauge (g i)
  gauge_h (i) : Gauge (h i)
  factor (M : ℝ) (ε : ℝ) (hM : 0 < M) (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (C : I → α → ℕ → ℕ → ℂ)
      (L : I → B → ℕ → ℕ → ℂ) (R : I → α → ℕ → ℕ → ℂ),
      (∀ i x (j k : ℕ),
        (j.choose k : ℂ) * σ (z i x) ^ (j - k) =
        ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
          C i x p q * L i (u x) j p * R i x k q) ∧

      (∀ x (p q : I → ℕ), (∀ i, p i ≤ M*t) → (∀ i, q i ≤ M*t) →
        ‖∏ i, C i x (p i) (q i)‖ ≤ Real.exp (t*(theta + ε))) ∧
      (∀ i x (j p : ℕ), p ≤ j → j ≤ M*t →
        ‖L i (u x) j p‖ ≤ Real.exp (d*(b i).a*(j-p) + t*(g i (j/t) + ε))) ∧
      (∀ i x (k q : ℕ), q ≤ k → k ≤ M*t →
        ‖R i x k q‖ ≤ Real.exp (reach*(k-q) + t*(h i (k/t) + ε)))

def Cert.bound {b : I → Band} {z : I → α → 𝓞 K} {u : α → B}
    {σ : Arch K} {d : ℝ} (c : Cert b z u σ d) : ℝ :=
  c.theta + ∑ i, (expAvg (b i).a (c.g i) + expAvg (b i).b (c.h i))

end Cluster

/-- Log cardinality of readings. -/
def rangeLog {α : Type} {B : Type*} (f : α → B) : ℝ := Real.log (Nat.card (Set.range f))

/-- Configuration costs. -/
structure Costs (S : Scene) (K : Type) [Field K] [NumberField K] where
  cost {α : Type} [Finite α] [Nonempty α] (v : Flavor K) (x : Config S K α) : ℝ
  nonneg {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) :
    0 ≤ cost v x
  prod {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    cost v (x.prod y) = cost v x + cost v y
  pull {α β : Type} [Finite α] [Nonempty α] [Finite β] [Nonempty β]
    (v) {x : Config S K α} (hx : x.Valid) (e : β ≃ α) :
    cost v (Config.pull e x) = cost v x
  mono {α : Type} [Finite α] [Nonempty α] (v) {x y : Config S K α}
    (hx : x.Valid) (hy : y.Good) :
    cost v x ≤ cost v (x + y)
  free {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid)
    {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    cost v (x + record p f) = cost v x

  shift {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α} (hx : x.Valid) (c : ℝ) :
    cost v (Config.shift c x) = cost v x
  convex {α : Type} [Finite α] [Nonempty α] (v) {x y z : Config S K α}
    (hx : x.Valid) (hy : y.Valid) {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    cost v z ≤ (1-t)*cost v x + t*cost v y
  move {α : Type} [Finite α] [Nonempty α] (v) {x : Config S K α}
    {p q : S.Site} {d} (h : Scene.Step p q d) {B : Type} {f : α → B}
    (hx : (x + record p f).Valid) :
    cost v (x + record q f) ≤ cost v (x + record p f) + d * rangeLog f
  diag {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v) (α : Type) [Finite α] [Nonempty α] (a : S.Apt E)
    {s : Finset (FloorSpace E)} (hs : s.Nonempty) :
    cost v (∑ p ∈ s, record (a.site p) (@id α)) = gwidth s * Real.log (Nat.card α)
  pair (v) (α : Type) [Finite α] [Nonempty α] {p q : S.Site} {d} (h : Scene.Step p q d) :
    cost v (record p (@id α) + record q id) = d * Real.log (Nat.card α)

  copy {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type} [Finite α] [Nonempty α]
    {v : Flavor K} (hv : v.NA) {x : Config S K α} (hx : x.Valid) (a : S.Apt E)
    {s r : Finset (FloorSpace E)} (hs : s.Nonempty) (hr : s ⊆ r)
    {B : Type} {f : α → B} (h : ∀ p ∈ s, x.Holds (a.site p) f) :
    cost v (x + ∑ p ∈ r, record (a.site p) f)
      ≤ cost v x + (gwidth r - gwidth s) * rangeLog f
  held_sensor {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) {z : Sensor K α} (hz : 0 ≤ z.size)
    (h : x.Holds (S.core z.plus) z.read) :
    cost v (x + sensor z) = cost v x
  mask_zero {α : Type} [Finite α] [Nonempty α] {v : Flavor K} (hv : v.NA)
    {x : Config S K α} (hx : x.Valid) (b f c) :
    cost v (x + mask b f c 0) = cost v (x + record (S.core c) f)
  scale {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {t : ℝ} (ht : 0 ≤ t) : cost .cold (Config.scale t x) = t * cost .cold x
  arch_held {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read)
    {σ : Arch K} {β : ℝ} (hβ : 1 ≤ β)
    (hb : ∀ i, β + Real.log (max 1 ‖σ (z.read i)‖) ≤ z.size * z.band.a) :
    cost (.arch σ) (x + sensor z) ≤ cost (.arch σ) x + 100 * Real.exp (-β) / z.band.a
  fees : Fees K
  fin_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (v : FinPlace K) : cost (.fin v) x ≤ cost .cold x
  arch_le {α : Type} [Finite α] [Nonempty α] {x : Config S K α}
    (hx : x.Valid) (σ : Arch K) : cost (.arch σ) x ≤ cost .cold x + fees.total x
  pf {α : Type} [Finite α] [Nonempty α] {x : Config S K α} (hx : x.Valid)
    (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (cost .cold x - cost (.fin v) x) ≤ ∑ σ, (cost (.arch σ) x - cost .cold x)
  cert {α B I : Type} [Finite α] [Nonempty α] [Fintype I]
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → B} {σ : Arch K} {d : ℝ}
    (hd : 0 < d) (c : Cert b z u σ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop,
      cost (.arch σ) (cluster S b z s + record (S.core d) u)
        ≤ s * (Real.log (Nat.card α) + ∑ i, (b i).rate) + d * rangeLog u + c.bound + ε

end OAI.NumberTheory.RankCircuits.Config
