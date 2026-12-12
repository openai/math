module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
public import OAI.NumberTheory.Transcendence.Groups.Lie.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Geometry around development

For *Grothendieck–André and Mumford–Tate* §10. See GermGeometry notes. Relative to a distinguished de Rham frame,
the development is `P : H.Mark → GL n ℂ`. Write `glow P b` for the
normalized germ at b. We work in the regime where this has full rank
(the Joint theorem will in fact force us into that regime).
Thus standard submersion geometry for analytic maps into matrix groups
will suffice here (`Clear`).

Uses/adapts project throughout (in particular group Lie theory;
for analytic coordinates see also Groups.Lie.AnalyticChart).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry

open Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator
open PeriodBounds.MarkedSystems Groups
open KaehlerDifferential

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

local notation "Mat" => Matrix n n ℂ

/-- Normalized germ at b (whole function on the mark space). -/
def glow (P : H.Mark → GL n ℂ) (b s : H.Mark) : GL n ℂ :=
  (P b)⁻¹ * P s

@[simp] lemma glow_base (P : H.Mark → GL n ℂ) (b : H.Mark) : glow P b b = 1 :=
  inv_mul_cancel _

/-- Evaluate a family of forms at one point. -/
def readings {ι : Type} (ξ : ι → Ω[H.A⁄ℚ]) (b : H.Mark) :
    Tang b →ₗ[ℂ] (ι → ℂ) where
  toFun u i := u (ξ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma readings_apply {ι : Type} (ξ : ι → Ω[H.A⁄ℚ]) (b : H.Mark) (u : Tang b) (i) :
    readings ξ b u i = u (ξ i) := rfl

/-- Coefficients of the algebraic differential form at one point
(viewed as a linear map). -/
def ray (ω : Matrix n n Ω[H.A⁄ℚ]) (b : H.Mark) : Tang b →ₗ[ℂ] Mat where
  toFun u := ω.map u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq n] [Fintype n] in
lemma ray_apply (ω : Matrix n n Ω[H.A⁄ℚ]) (b : H.Mark) (u : Tang b) :
    ray ω b u = ω.map u := rfl

/-- Full Lie-algebra image. -/
def Full (ω : Matrix n n Ω[H.A⁄ℚ]) (M : Subgroup (GL n ℂ)) (b : H.Mark) : Prop :=
  LinearMap.range (ray ω b) = (lieOf M).toSubmodule

/-- Local analytic splitting of `glow P b` over M, extending to a matrix neighborhood. -/
def Split (P : H.Mark → GL n ℂ) (M : Subgroup (GL n ℂ)) (b : H.Mark) : Prop :=
  ∃ h : Mat → H.Mark, h 1 = b ∧ Glass h 1 ∧
    ∀ᶠ g in 𝓝 (1 : GL n ℂ), g ∈ M → glow P b (h g.val) = g

/-- Image contains the subgroup germ, as filter germs at 1. -/
def Contains (P : H.Mark → GL n ℂ) (b : H.Mark) (M : Subgroup (GL n ℂ)) : Prop :=
  𝓝[(M : Set (GL n ℂ))] (1 : GL n ℂ) ≤ Filter.map (glow P b) (𝓝 b)

section

variable {P : H.Mark → GL n ℂ} {M M' : Subgroup (GL n ℂ)} {b : H.Mark}

lemma Split.contains (h : Split P M b) : Contains P b M := by
  obtain ⟨f,e,hf,right⟩ := h
  have tends : Tendsto (fun g : GL n ℂ => f g.val) (𝓝 1) (𝓝 b) := by
    rw [← e]
    exact hf.cont.tendsto.comp (Units.continuous_val.tendsto 1)
  intro S hS
  have ev : ∀ᶠ s in 𝓝 b, glow P b s ∈ S := hS
  change ∀ᶠ g in 𝓝[(M : Set (GL n ℂ))] (1 : GL n ℂ), g ∈ S
  rw [eventually_nhdsWithin_iff]
  filter_upwards [right, tends.eventually ev] with g h hg m
  exact h m ▸ hg

lemma Contains.mono (h : Contains P b M) (le : M' ≤ M) : Contains P b M' :=
  (nhdsWithin_mono _ (show (M' : Set (GL n ℂ)) ⊆ M from le)).trans h

end

/-- Local analytic self-coordinate with derivative identity. -/
structure Tune {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) (u v : E → E) : Prop where
  maps : u x = y
  analytic : AnalyticAt ℂ u x
  deriv : HasFDerivAt u (.id ℂ E) x
  analytic_inv : AnalyticAt ℂ v y
  source : ∀ᶠ z in 𝓝 x, v (u z) = z
  target : ∀ᶠ z in 𝓝 y, u (v z) = z

/-- Coordinate on matrix space straightening all algebraic subgroups locally.
The inverse at zero is matrix exponential. -/
structure Cloud (L : Mat → Mat) : Prop where
  chart : Tune 1 0 L NormedSpace.exp
  subgroup (M : Subgroup (GL n ℂ)) (h : ZClosed (M : Set (GL n ℂ))) :
    ∀ᶠ y in 𝓝 (1 : Mat), (∃ g ∈ M, (g : GL n ℂ).val = y) ↔ L y ∈ lieOf M

/-- In analytic coordinates at b the germ is exactly its differential,
and all subgroup germs identify with Lie algebras in the same chart. -/
def Straight (P : H.Mark → GL n ℂ) (ω : Matrix n n Ω[H.A⁄ℚ]) (b : H.Mark) : Prop :=
  ∃ L : Mat → Mat, Cloud L ∧
    ∀ {ι : Type} [Fintype ι] {t : ι → H.A} {p : (ι → ℂ) → H.Mark} {x}
      (c : Portal t p x) (e : p x = b),
      ∃ u v : (ι → ℂ) → (ι → ℂ), Tune x 0 u v ∧
        ∀ᶠ y in 𝓝 x, L (glow P b (p y)).val =
          ray ω b (c.glass.tangentAt e (u y))

/-- Properties of any such analytic map into a matrix group. -/
structure Clear (P : H.Mark → GL n ℂ) (ω : Matrix n n Ω[H.A⁄ℚ])
    (M : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (M : Set (GL n ℂ))
  lands (s : H.Mark) : P s ∈ M
  analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : E → H.Mark} {x} (h : Glass g x) :
    AnalyticAt ℂ (fun y => (P (g y)).val) x
  disc (g : Plot H) :
    HasDerivAt (fun z => (P (g.pt z)).val) ((P (g.pt 0)).val * ray ω _ g.hit) 0

/-- Analytic backing. -/
structure FlagTests (P : H.Mark → GL n ℂ) (ω : Matrix n n Ω[H.A⁄ℚ])
    (M : Subgroup (GL n ℂ)) : Prop extends Clear P ω M where
  analytic_glow {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : E → H.Mark} {x} (h : Glass g x) (b : H.Mark) :
    AnalyticAt ℂ (fun y => (glow P b (g y)).val) x
  center {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : E → H.Mark} {x} (h : Glass g x) {b} (e : g x = b) (v : E) :
    fderiv ℂ (fun y => (glow P b (g y)).val) x v = ray ω b (h.tangentAt e v)
  lies {G : Subgroup (GL n ℂ)}
    (g : Plot H) (h : ∀ᶠ z in 𝓝 (0 : ℂ), P (g.pt z) ∈ G) :
    ray ω _ g.hit ∈ lieOf G
  upper (b : H.Mark) : LinearMap.range (ray ω b) ≤ (lieOf M).toSubmodule
  split {b : H.Mark} (h : Full ω M b) : Split P M b
  straight {b : H.Mark} (h : Full ω M b) : Straight P ω b

/-! ## Main properties in development -/

/-- A regular function that is not constant over ℂ. -/
def Nonconstant {H : Hall} (f : H.A) : Prop := ¬ ∃ z : ℂ, ∀ b, H.eval b f = z

/-- `df` does not vanish at b. -/
def CuspComparison (f : H.A) (b : H.Mark) : Prop :=
  ∃ v : Tang b, v (D ℚ H.A f) ≠ 0

/-- Detection for all regular functions. -/
structure Heat (x : H.Mark) : Prop where
  value {f : H.A} (h : Nonconstant f) : Transcendental ℚ (H.eval x f)
  spark {f : H.A} (h : Nonconstant f) : CuspComparison f x
  detect (f : H.A) : ∃ S : Finset H.A, ∀ b,
    CuspComparison f b ↔ ∃ a ∈ S, H.eval b a ≠ 0

variable (P : H.Mark → GL n ℂ) (ω : Matrix n n Ω[H.A⁄ℚ])
variable (M : Subgroup (GL n ℂ))

/-- Constant rank. -/
def EvenRank : Prop := ∀ b b' : H.Mark,
  Module.finrank ℂ (LinearMap.range (ray ω b)) =
    Module.finrank ℂ (LinearMap.range (ray ω b'))

/-- The form belongs to 1-forms ⊗ Lie(M) with Lie(M) taken over ℚ. -/
def Warm : Prop :=
  ∃ (k : ℕ) (m : Fin k → Matrix n n ℚ) (η : Fin k → Ω[H.A⁄ℚ]),
    (∀ r, (m r).map (algebraMap ℚ ℂ) ∈ lieOf M) ∧
    ∀ i j, ω i j = ∑ r, m r i j • η r

/-- Group meets all three conditions at b (contains witness v). -/
def Flash (b : H.Mark) (f : H.A) (G : Subgroup (GL n ℂ)) : Prop :=
  Contains P b G ∧ ∃ v : Tang b, ray ω b v ∈ lieOf G ∧ v (D ℚ H.A f) ≠ 0

/-- Conclusions of the development theorem at a section through x.
See also separate statement about field discrepancies, in any frames. -/
structure Day (x : H.Mark) : Prop extends FlagTests P ω M, Heat x where
  cont : Continuous P
  through : P x = 1
  change (b b' : H.Mark) (e : H.loc b = H.loc b') :
    ∃ m ∈ M, ∀ᶠ z : H.Mark × H.Mark in 𝓝 (b, b'), H.loc z.1 = H.loc z.2 →
      P z.2 = m * P z.1 ∧ glow P b z.1 = glow P b' z.2
  warm : Warm ω M
  full : Full ω M x
  zone : ∃ r : H.A, H.eval x r ≠ 0 ∧ ∀ b, H.eval b r ≠ 0 → Full ω M b
  near : ∀ᶠ b in 𝓝 x, Full ω M b
  even (h : EvenRank ω) (b) : Full ω M b

  /-- `Y_b` is exactly the group germ. (Also see `straight`.) -/
  image {b} (h : Full ω M b) :
    Filter.map (glow P b) (𝓝 b) = 𝓝[(M : Set (GL n ℂ))] (1 : GL n ℂ)

  /-- Proposition 10.1 (in fact with G = M). -/
  flash {f} (h : Nonconstant f) : Flash P ω x f M

  /-- Smooth inverse image: in suitable coordinates it's exactly the linear space. -/
  screen {b} (h : Full ω M b) (G : Subgroup (GL n ℂ))
    (hg : ZClosed (G : Set (GL n ℂ)))
    {ι : Type} [Fintype ι] {t : ι → H.A} {p : (ι → ℂ) → H.Mark} {z}
    (c : Portal t p z) (e : p z = b) :
    ∃ u v : (ι → ℂ) → (ι → ℂ), Tune z 0 u v ∧
      ∀ᶠ y in 𝓝 z, glow P b (p y) ∈ G ↔ ray ω b (c.glass.tangentAt e (u y)) ∈ lieOf G

  /-- Transfer (1) and stronger than (3): test list empty. -/
  contains {b} (h : Full ω M b) {G} (le : G ≤ M) : Contains P b G

  /-- Transfer (2) for *any* family including M (so applies to stabilizers by *Grothendieck–André and Mumford–Tate* 9.1).
  In particular Zariski-open test on the `Full` locus, always met at x for nonconstant f. -/
  transfer {b} (h : Full ω M b) (f) (A : Set (Subgroup (GL n ℂ))) (hA : M ∈ A) :
    (∃ G ∈ A, Flash P ω b f G) ↔ CuspComparison f b

end OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry
