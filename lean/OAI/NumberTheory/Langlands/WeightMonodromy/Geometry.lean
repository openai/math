module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Slots
public import OAI.NumberTheory.Langlands.MeasureDefs
public import OAI.Analysis.Langlands.Square.Measure
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod

/-!
# Basic geometry of finite slots

API used in the finite constructions (pressure certificates).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticIntersections

open EN NumberField Analysis.Langlands.Square
open scoped MeasureTheory

variable {G : Geo finiteKit}

/-- Q is contraction of P from the origin, at any precision representing P. -/
structure Echo.ContractsTo {R : Type} [AddCommGroup R]
    (P : Echo G R) (t : ℝ) (Q : Echo G R) : Prop where
  atFit {A : Type} [AddCommGroup A] [Finite A] {p : R →+ A} :
    P.Fits p → Q.Fits p ∧ interp 0 (P.view p).state t = (Q.view p).state

abbrev digitMod (p : ℕ) [Fact p.Prime] (n : ℕ) : ℕ+ :=
  ⟨p^n, pow_pos (Fact.out (p := p.Prime)).pos _⟩

abbrev Digit (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) :=
  OKMod K (digitMod p n)

/-- The quotient map for specifying echoes. -/
def digit (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : 𝓞 K →+ Digit K p n :=
  (OKMod.mk K _).toAddMonoidHom

lemma digit_surjective (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective (digit K p n) :=
  OKMod.surjective_mk K _

namespace Slots

variable {K : GField} {p : ℕ} [Fact p.Prime]

/-- Clean band for label separation: labels in any one fiber differ on residue. -/
def Clean (K : GField) (σ : K →+* Cp p) (J : Band K.G) : Prop :=
  ∀ ⦃r⦄ ⦃a b : K.G⦄, (r,a) ∈ J → (r,b) ∈ J →
    (∀ x : 𝓞 K, ‖σ (a x) - σ (b x)‖ < 1) → a = b

/-- Labels are all distinguished on residue (the unramified case). -/
def Uncolored (K : GField) (σ : K →+* Cp p) : Prop :=
  ∀ a b : K.G, (∀ x : 𝓞 K, ‖σ (a x) - σ (b x)‖ < 1) → a = b

lemma Uncolored.clean {σ : K →+* Cp p} (h : Uncolored K σ) (J : Band K.G) :
    Clean K σ J :=
  fun _ a b _ _ => h a b

lemma Clean.mono {σ : K →+* Cp p} {J J' : Band K.G}
    (h : Clean K σ J') (le : J ≤ J') : Clean K σ J :=
  fun _ _ _ h₁ h₂ => h (le h₁) (le h₂)

lemma clean_one (σ : K →+* Cp p) (a : K.G) (l u : ℝ) :
    Clean K σ (.one a l u) := by
  intro _ b c hb hc _
  exact (show b = a from hb.2).trans (show c = a from hc.2).symm

/-- Geometry through boxes and ramps, shared by ordinary and zoomed slots. -/
structure Geometry (S : Slots G K) (σ : K →+* Cp p) : Prop where
  box_bound (J s n h) : (S.box J s n h).Bound (max h 0)
  box_mono {J J'} {s s' : Set Angle} {n n' h h'} : J ≤ J' → s ≤ᵐ[ω] s' → n ≤ n' → h ≤ max h' 0 →
    S.box J s n h ≤ S.box J' s' n' h'
  box_len (J s n h) : (S.box J s n h).len =
    ω.real s * J.mass * n * max h 0
  box_sq (J s n h) : (S.box J s n h).sq =
    ω.real s * J.mass * n * (max h 0)^2
  box_trim (J s n h) {r : ℝ} : 0 ≤ r →
    (S.box J s n h).trim r = S.box J s n (min h r)
  box_drop (J s n h) {r : ℝ} : 0 ≤ r →
    (S.box J s n h).drop r = S.box J s n (h-r)
  box_contracts (J s n h) {r : ℝ} : 0 ≤ r → r ≤ 1 →
    (S.box J s n h).ContractsTo r (S.box J s n (r*h))
  box_union (J s s' n h) : S.box J (s ∪ s') n h =
    S.box J s n h ⊔ S.box J s' n h
  box_sup {J J' : Band K.G} (s n h) : (J ⊔ J').span ≤ Real.log p →
    Clean K σ (J ⊔ J') →
    S.box (J ⊔ J') s n h = S.box J s n h ⊔ S.box J' s n h
  box_mul (J s n h) (a : 𝓞 K) :
    (S.box J s n h).pull (AddMonoidHom.mulLeft a) ≤ S.box J s n h

  step_len (J s n) {t} : AntitoneOn t (Set.Iio n) →
    (S.step J s n t).len = ω.real s * J.mass * ∑ i ∈ Finset.range n, max (t i) 0
  step_sq (J s n) {t} : AntitoneOn t (Set.Iio n) →
    (S.step J s n t).sq = ω.real s * J.mass * ∑ i ∈ Finset.range n, (max (t i) 0)^2
  step_trim (J s n) {t} {r : ℝ} : AntitoneOn t (Set.Iio n) → 0 ≤ r →
    (S.step J s n t).trim r = S.step J s n (fun i => min (t i) r)
  step_drop (J s n t) {r : ℝ} : 0 ≤ r →
    (S.step J s n t).drop r = S.step J s n (fun i => t i - r)
  step_contracts (J s n) {t} {r : ℝ} : AntitoneOn t (Set.Iio n) → 0 ≤ r → r ≤ 1 →
    (S.step J s n t).ContractsTo r (S.step J s n (fun i => r*t i))

  box_fits {J : Band K.G} (s n) {h : ℝ} {b k : ℕ} : J.span ≤ b * Real.log p →
    h ≤ (k+1 : ℝ) * Real.log p * Real.exp J.left →
    (S.box J s n h).Fits (digit K p (b*n+k))

/-- Stronger precision fit for zoomed slots. -/
def FitsAll (p : ℕ) [Fact p.Prime] (S : Slots G K) : Prop :=
  ∀ {J : Band K.G} (s n h) {b : ℕ}, J.span ≤ b * Real.log p →
    (S.box J s n h).Fits (digit K p (b*n))

/-- A cofactor estimate for wide rectangles. Needed outside the zoom. -/
def Cofactor (S : Slots G K) : Prop :=
  ∀ {ι : Type} (b : Finset ι) (J : ι → Band K.G) (W : Band K.G),
    W ≤ b.sup J → ∃ C : ℝ, 0 ≤ C ∧
      ∀ s h, S.box W s 1 h ≤ b.sup (fun i => S.box (J i) s 1 (h+C))

end Slots

/-- Rational requests on an interval dominate any label requests on it,
upon precomposition along *any additive map* from the bottom field's integers. -/
def Jets.OverRat {p : ℕ} [Fact p.Prime] (D : Jets G p) : Prop :=
  ∀ (K : GField) (σ : K →+* Cp p) (τ : (⊥ : GField) →+* Cp p)
    (a : 𝓞 (⊥ : GField) →+ 𝓞 K) (l u s n h),
    ((D.slots K σ).box (.Ico l u) s n h).pull a ≤
    (D.slots ⊥ τ).box (.Ico l u) s n h

end OAI.NumberTheory.Langlands.WeightMonodromy
