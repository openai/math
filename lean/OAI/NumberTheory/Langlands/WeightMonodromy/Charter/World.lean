module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Scene

/-! # Charter: global setup -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

open Filter Function _root_.NumberField Topology
set_option autoImplicit false

/-- Explicit properties of the NP background used here. -/
structure Background : Prop where
  residue {K : Type} [Field K] [NumberField K] (v : FinPlace K) :
    v.q = Nat.card (𝓞 K ⧸ v.asIdeal) ∧ 1 < v.q ∧ v.p.val = ringChar (𝓞 K ⧸ v.asIdeal)
  alg (K : Type) [Field K] : IsAlgClosure K (AlgClosure K)
  norm (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    (x : K) : ‖algebraMap K (AlgClosure K) x‖ = ‖x‖

variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Field F] [NumberField F]

section
variable {v : FinPlace F}

/-- The site really is the normalized completion (and choice
of localization), and W really is the Weil group: degree-zero
identifies with all inertia, and the distinguished element of
degree one lifts arithmetic Frobenius. -/
structure Site.Spec (s : Site v) : Prop where
  dense : DenseRange s.inc
  norm_p : ‖(v.p.val : s.K)‖ = (v.p.val : ℝ)⁻¹
  center (x : 𝓞 F) : ‖s.inc x‖ < 1 ↔ x ∈ v.asIdeal
  over (x) : s.bar (algebraMap F _ x) = algebraMap s.K _ (s.inc x)
  equivariant (g x) : s.bar (s.gal g x) = g (s.bar x)
  continuous : Continuous s.gal
  injective : Injective s.send
  degree (x y) : s.deg (x * y) = s.deg x + s.deg y
  inertia (g : AbsGal s.K) :
    (∃ x, s.deg x = 0 ∧ s.send x = g) ↔ ∀ a, ‖a‖ ≤ 1 → ‖g a - a‖ < 1
  one : s.deg s.frob = 1
  lift (a) : ‖a‖ ≤ 1 → ‖s.send s.frob a - a ^ v.q‖ < 1

variable {s : Site v} {k W : Type} [Field k] [Group W]

structure Pair.Valid (s : Site v) (d : Pair k s.W) : Prop where
  nil : IsNilpotent d.N
  relation (g) : d.r.ρ g * d.N = (v.q : k) ^ s.deg g • (d.N * d.r.ρ g)
  smooth : ∃ U ∈ 𝓝 (1 : AbsGal s.K),
    ∀ g, s.deg g = 0 → s.send g ∈ U → d.r.ρ g = 1

structure Vista.Properties (u : Vista p s) : Prop where
  valid {X} : u.good X → (u.wd X).Valid s
  dim {X} : u.good X → (u.wd X).r.dim = X.dim
  ht {X} : u.good X → v.p.val = p → ∀ τ, (u.ht X τ).card = X.dim
  embeds {X Y} : u.good X → u.good Y → ∀ f : X.Hom Y, Injective f → Injective (u.fmap f)
  maps {X Y} : u.good X → u.good Y → ∀ (f : X.Hom Y) (x),
    (∀ g, u.fmap f ((u.wd X).r.ρ g x) = (u.wd Y).r.ρ g (u.fmap f x)) ∧
    u.fmap f ((u.wd X).N x) = (u.wd Y).N (u.fmap f x)
  sub {X} : u.good X → ∀ S, u.good (X.sub S)

/-- Centered monodromy filtration, g-stable for all g. -/
structure Monodromy (d : Pair k W) (M : ℤ → Submodule k d.r) : Prop where
  mono : Monotone M
  lo : ∃ j, M j = ⊥
  hi : ∃ j, M j = ⊤
  stable (g j) : ∀ x ∈ M j, d.r.ρ g x ∈ M j
  shift (j) : ∀ x ∈ M j, d.N x ∈ M (j-2)
  inj (j : ℕ) : ∀ x ∈ M j, (d.N ^ j) x ∈ M (-(j:ℤ) - 1) → x ∈ M ((j:ℤ)-1)
  surj (j : ℕ) : ∀ y ∈ M (-(j:ℤ)), ∃ x ∈ M j, y - (d.N ^ j) x ∈ M (-(j:ℤ) - 1)

end

/-- Global theory data for F. -/
structure World (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] where
  s (v : FinPlace F) : Site v
  view (v : FinPlace F) : Vista p (s v)
  ht : GaloisRep p F → (F →+* QpBar p) → Multiset ℤ
  M (X : GaloisRep p F) (v : FinPlace F) :
    ℤ → Submodule (QpBar p) ((view v).wd (X.comp (s v).gal)).r
  χ : AbsGal F →* QpBar p

namespace World

section
variable (w : World p F) (X : GaloisRep p F) (v : FinPlace F)

abbrev loc := X.comp (w.s v).gal
abbrev D := (w.view v).wd (w.loc X v)
abbrev tate := FRep.line w.χ

def Unramified : Prop :=
  ∀ g, (w.s v).deg g = 0 → (w.loc X v).ρ ((w.s v).send g) = 1

def FinitelyRamified : Prop := {v | ¬w.Unramified X v}.Finite

def Geometric : Prop :=
  X.IsContinuous ∧ w.FinitelyRamified X ∧
    ∀ v : FinPlace F, v.p.val = p → (w.view v).good (w.loc X v)

/-- Twice the mean HT weight (reads as zero in dimension zero). -/
def weight : ℚ :=
  2 * (∑ᶠ τ, ((w.ht X τ).sum : ℚ)) / ((Module.finrank ℚ F : ℚ) * X.dim)

/-- All simple factors have weight a. -/
def OneWeight (a : ℚ) : Prop :=
  ∀ Y, FRep.Simple Y → Y.IsSubquotient X → w.weight Y = a

end

structure Basics (w : World p F) : Prop where
  sites (v) : (w.s v).Spec
  views (v) : (w.view v).Properties
  local_good {X} : w.Geometric X → ∀ v, (w.view v).good (w.loc X v)
  extend (τ) : ∃ v : FinPlace F, v.p.val = p ∧
    ∃ f : Socket (w.s v).K p, f.val.comp (w.s v).inc = τ
  labels {X} : w.Geometric X → ∀ v : FinPlace F, v.p.val = p →
    ∀ f : Socket (w.s v).K p,
      w.ht X (f.val.comp (w.s v).inc) = (w.view v).ht (w.loc X v) f
  length {X} : w.Geometric X → ∀ τ, (w.ht X τ).card = X.dim
  embeddings : Nat.card (F →+* QpBar p) = Module.finrank ℚ F
  degree : 0 < Module.finrank ℚ F
  sockets (v) : Nonempty (Socket (w.s v).K p) ↔ v.p.val = p
  simple {X : GaloisRep p F} : X.Simple → 0 < X.dim
  subquotient {X Y} : w.Geometric X → FRep.IsSubquotient Y X → w.Geometric Y
  iso {X Y} : w.Geometric X → FRep.Iso X Y → w.ht X = w.ht Y ∧ w.weight X = w.weight Y
  filtration {X} : w.Geometric X → ∀ v, Monodromy (w.D X v) (w.M X v)
  cyclotomic (g) (n : ℕ) : ∃ a : ℕ, ‖w.χ g - a‖ ≤ (p : ℝ)⁻¹ ^ n ∧
    ∀ z, z ^ (p ^ n) = 1 → g z = z ^ a
  orientation : w.Geometric w.tate ∧ ∀ τ, w.ht w.tate τ = {1}

end World

abbrev Library (p : ℕ) [Fact p.Prime] :=
  ∀ (F : Type) [Field F] [NumberField F], World p F

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
