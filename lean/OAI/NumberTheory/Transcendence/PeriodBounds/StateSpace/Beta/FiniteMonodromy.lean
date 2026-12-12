module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff

/-!
# Finite monodromy for wire costs

Specifications toward

* *Arithmetic estimates* Prop D.8 (cost inequality for splitting with finite monodromy),
* §D.6 (same, grading in the presence of caps),
* §E.9 (extension to cusps; partner module `Pricing`).

These formulations allow arbitrary finite W-isometric monodromy for
the cost, and in particular for splitting only ask that the monodromy
preserve the product subset. This is useful for label permutations at
higher replica levels too.

`Expo.cash` denotes cost, intended with any compatible primitive in the
finite monodromy case. `Arena.total` uses the tariff primitive and is
intended for the more specific situation of monodromy by alphabet
permutations.

`Expo.FinitePricing`, `ArenaPricing`: facts about costs.
`Arena.Menu`: the split + grading inequalities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory
open scoped OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence.Schanuel unitInterval

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}

namespace Expo

variable {X : Type*} [MetricSpace X] [WSpace X]

/-- Field with finite monodromy. -/
structure Tame (Ω : Expo p)
    (ρ : deck p →* (X ≃ᵢ X)) (f : T → X) : Prop where
  finite : Finite ρ.range
  maps (γ) : WMap (ρ γ)
  eqv : Equivariant ρ f
  span : ∃ d, Ω.Span d f

variable [Space X]

def cash (Ω : Expo p) (f : T → X) : ℝ :=
  Classical.epsilon fun c =>
    ∃ ρ, ∃ B : Form X, Ω.Tame ρ f ∧ B.Valid ∧ (∀ γ, B.MapsTo B (ρ γ)) ∧ Ω.J B f = c

universe u

structure Schedule (Ω : Expo p) (X : Type u)
    [MetricSpace X] [WSpace X] [Space X] : Prop where
  primitive {ρ} {f : T → X} (hf : Ω.Tame ρ f) :
    ∃ B : Form X, B.Valid ∧ ∀ γ, B.MapsTo B (ρ γ)
  eq {ρ} {f : T → X} (hf : Ω.Tame ρ f)
      {B : Form X} (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) :
    Ω.cash f = Ω.J B f
  nonneg {ρ} {f : T → X} (hf : Ω.Tame ρ f) : 0 ≤ Ω.cash f
  const (x : X) : Ω.cash (fun _ => x) = 0
  convex {ρ} {f g : T → X} (hf : Ω.Tame ρ f) (hg : Ω.Tame ρ g) (r : I) :
    Ω.Tame ρ (fun x => chord (f x) (g x) r) ∧
    Ω.cash (fun x => chord (f x) (g x) r) ≤ (1 - (r : ℝ)) * Ω.cash f + (r : ℝ) * Ω.cash g
  center {ρ} {u : T → C(Circle, X)}
      (hu : ∀ z, Ω.Tame ρ (fun x => u x z)) (hs : ∃ d, ∀ z, Ω.Span d (fun x => u x z)) :
    Ω.Tame ρ (fun x => wCenter (u x)) ∧
    Measurable (fun z => Ω.cash (fun x => u x z)) ∧
    Integrable (fun z => Ω.cash (fun x => u x z)) OAI.Analysis.Harmonic.circleMeasure ∧
    Ω.cash (fun x => wCenter (u x)) ≤ ∫ z, Ω.cash (fun x => u x z) ∂OAI.Analysis.Harmonic.circleMeasure
  embedding {Y : Type u} [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      {i : X → Y} (hi : WMap i) (hd : Isometry i)
      {ρ τ} {f : T → X} (hf : Ω.Tame ρ f) (hg : Ω.Tame τ (i ∘ f)) :
    Ω.cash (i ∘ f) = Ω.cash f
  pair {Y Z : Type u}
      [MetricSpace Y] [CompleteSpace Y] [Nonempty Y]
      [WSpace Y] [Space Y] [DiskSpace Y] [PureSpace Y]
      [MetricSpace Z] [CompleteSpace Z] [Nonempty Z]
      [WSpace Z] [Space Z] [DiskSpace Z] [PureSpace Z]
      {i : X → Y → Z} (hi : WMap₂ i)
      (hd : ∀ a b x y, dist (i a x) (i b y) ^ 2 = dist a b ^ 2 + dist x y ^ 2)
      {ρ τ μ} {f : T → X} {g : T → Y}
      (hf : Ω.Tame ρ f) (hg : Ω.Tame τ g)
      (hh : Ω.Tame μ (fun x => i (f x) (g x))) :
    Ω.cash (fun x => i (f x) (g x)) = Ω.cash f + Ω.cash g

class FinitePricing : Prop where
  schedule {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
      (Ω : Expo p) (X : Type 1) [MetricSpace X] [CompleteSpace X] [Nonempty X]
      [WSpace X] [Space X] [DiskSpace X] [PureSpace X] :
    Schedule Ω X

end Expo

namespace Arena
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

section
variable [Digit]

/-- Action on states from a label action; see `ArenaPricing.monodromy`. -/
def monodromy (A : Arena) {Γ X : Type} [Group Γ] (ρ : Γ →* Equiv.Perm X) :
    Γ →* (A X ≃ᵢ A X) :=
  Classical.epsilon fun τ => ∀ γ x, τ γ x = run (ρ γ) x

/-- Finite-monodromy circuit inequalities. -/
structure Menu (A : Arena) (Ω : Expo p) : Prop where
  /-- Splitting decreases total cost for any finite monodromy
  preserving the split subset. -/
  projection {Q K : Type} [Alphabet Q] [Alphabet K] {ρ} {f : T → A (Q × K)}
      (hf : Ω.Tame ρ f)
      (hs : ∀ γ (a : A Q) (b : A K), ∃ c : A Q, ∃ d : A K, ρ γ (a ⊠ b) = c ⊠ d) :
    Ω.Tame ρ (fun x => splitState (f x)) ∧ Ω.cash (fun x => splitState (f x)) ≤ Ω.cash f
  /-- In particular for monodromy separately permuting the labels. -/
  split {Q K : Type} [Alphabet Q] [Alphabet K] {ρ} {f : T → A (Q × K)}
      (hf : A.Hosts Ω ρ f)
      {τ : deck p →* Equiv.Perm Q} {μ : deck p →* Equiv.Perm K}
      (hs : ∀ γ, ρ γ = Equiv.prodCongr (τ γ) (μ γ)) :
    A.Hosts Ω ρ (fun x => splitState (f x)) ∧
    A.Hosts Ω τ (fun x => splitQ (f x)) ∧ A.Hosts Ω μ (fun x => splitK (f x)) ∧
    A.total Ω (fun x => splitQ (f x)) + A.total Ω (fun x => splitK (f x)) ≤ A.total Ω f ∧
    A.total Ω (fun x => splitState (f x)) ≤ A.total Ω f
  /-- Whenever the graded outputs furnish finite-monodromy fields. -/
  grading {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) {ρ} {f : T → A X} (hf : Ω.Tame ρ f)
      {τ μ} (hq : Ω.Tame τ (fun x => gradeQ e (f x)))
      (hk : Ω.Tame μ (fun x => gradeK e (f x))) :
    Ω.cash (fun x => gradeQ e (f x)) + Ω.cash (fun x => gradeK e (f x)) ≤ Ω.cash f
  /-- In particular, with separate permutations... -/
  grade {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      (e : X ≃ Q × K) {ρ} {f : T → A X} (hf : A.Hosts Ω ρ f)
      {τ : deck p →* Equiv.Perm Q} {μ : deck p →* Equiv.Perm K}
      (hs : ∀ γ x, e (ρ γ x) = (τ γ (e x).1, μ γ (e x).2)) :
    A.Hosts Ω τ (fun x => gradeQ e (f x)) ∧ A.Hosts Ω μ (fun x => gradeK e (f x)) ∧
    A.total Ω (fun x => gradeQ e (f x)) + A.total Ω (fun x => gradeK e (f x)) ≤ A.total Ω f
  /-- ... and, in the presence of caps, also with flag-preserving automorphisms. -/
  gradeFlag {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e) {ρ} {f : T → A X} (hf : A.Hosts Ω ρ f)
      (hc : ∀ x, ∃ s : Therm, Caps s.l s.u (f x))
      {τ : deck p →* Equiv.Perm Q} {μ : deck p →* Equiv.Perm K}
      (hs : ∀ γ, Triangular e e (ρ γ) (τ γ) (μ γ)) :
    A.Hosts Ω τ (fun x => gradeQ e (f x)) ∧ A.Hosts Ω μ (fun x => gradeK e (f x)) ∧
    A.total Ω (fun x => gradeQ e (f x)) + A.total Ω (fun x => gradeK e (f x)) ≤ A.total Ω f
  tensor {Q K : Type} [Alphabet Q] [Alphabet K]
      {τ μ} {f : T → A Q} {g : T → A K}
      (hf : A.Hosts Ω τ f) (hg : A.Hosts Ω μ g) :
    (∃ ρ, A.Hosts Ω ρ (fun x => f x ⊠ g x) ∧ ∀ γ, ρ γ = Equiv.prodCongr (τ γ) (μ γ)) ∧
    A.total Ω (fun x => f x ⊠ g x) = A.total Ω f + A.total Ω g

end
end Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

class ArenaPricing : Prop where
  tariff [Digit] (A : Arena) [A.Spry] (X : Type) [Alphabet X] :
    Arena.IsTariff (A.tariff X)
  monodromy [Digit] (A : Arena) {X : Type}
      {Γ : Type} [Group Γ] (ρ : Γ →* Equiv.Perm X) (γ : Γ) (x : A X) :
    A.monodromy ρ γ x = run (ρ γ) x
  /-- Existence of the induced quotient and kernel actions for
  `Arena.Menu.gradeFlag`. -/
  induced {Γ : Type} [Group Γ] {X Q K : Type}
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e) (ρ : Γ →* Equiv.Perm X)
      (ha : ∀ γ x y, ρ γ (x + y) = ρ γ x + ρ γ y)
      (hs : ∀ γ x, he.proj x = 0 → he.proj (ρ γ x) = 0) :
    ∃ (τ : Γ →* Equiv.Perm Q) (μ : Γ →* Equiv.Perm K),
      (∀ γ x, he.proj (ρ γ x) = τ γ (he.proj x)) ∧
      (∀ γ k, ρ γ (he.incl k) = he.incl (μ γ k)) ∧
      ∀ γ, Triangular e e (ρ γ) (τ γ) (μ γ)
  via_cash [Digit] (A : Arena) [A.Spry]
      {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} (Ω : Expo p)
      {X : Type} [Alphabet X] {ρ} {f : T → A X} (hf : A.Hosts Ω ρ f) :
    Ω.Tame (A.monodromy ρ) f ∧ A.total Ω f = Ω.cash f

end OAI.NumberTheory.Transcendence.PeriodBounds
