module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem

/-! # Parameter families and the detection criterion

For *Arithmetic estimates* §8; `Sniffs` for the tests on the germ of the parameter family,
`Cover` for the relative finite cover on the spread and `PeriodObstruction`
for making such families with a second generic point. Part of the
`MarkedSystems` syntax conventions; inspired by/reuses earlier work,
including IteratedPeriods. See also `MarkedSystems.Presentation`.
-/

@[expose] public noncomputable section

open _root_.Topology Filter

namespace OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection

open MarkedSystems

variable {H J : Hall} {σ : Type}
variable {K : IntermediateField ℚ ℂ} {D : Desk K}

def lands (f : Pass J H) : Set J.Mark :=
  {x | f.pt (J.loc x) = H.a}

/-- Relative parameter chart: finite étale over a principal open of affine space. -/
structure Cover (f : Pass J H) (t : σ → J.A) : Prop where
  same : J.E = H.E
  etale : (MvPolynomial.eval₂Hom f.ψ t).Etale
  finite : ∃ (g : MvPolynomial σ H.A) (v : Localization.Away g →+* J.A),
    v.comp (algebraMap (MvPolynomial σ H.A) _) = MvPolynomial.eval₂Hom f.ψ t ∧
    v.Finite ∧ v.Etale ∧ Function.Injective v

def atK (f : Pass J D.toHall) : Set J.Mark :=
  {x | x ∈ lands f ∧ ∀ a, J.loc x a ∈ K}

/-- Initial parameter chart given by localization at g. -/
def AwayChart (f : Pass J H) (t : σ → J.A) (g : MvPolynomial σ H.A) : Prop :=
  letI := (MvPolynomial.eval₂Hom f.ψ t).toAlgebra
  IsLocalization.Away g J.A

/-- Generic parameter desk, with nonempty open parameter chart. -/
structure PeriodObstruction (D : Desk K) (σ : Type) where
  L : IntermediateField ℚ ℂ
  closed : IsAlgClosed L
  le : K ≤ L
  J : Desk L
  f : Pass J.toHall D.toHall
  t : σ → J.A
  pointed : f.Pointed
  cover : Cover f t
  /-- Cofinal parameter property, compatible with refined original desk. -/
  cofinal (J₁ : Desk L) (h : J ≤ J₁) (D₁ : Desk K) (_ : D ≤ D₁) :
    ∃ D₂, D₁ ≤ D₂ ∧ ∃ (J₂ : Desk L) (l : J₁ ≤ J₂), ∃ g : Pass J₂.toHall D₂.toHall,
      g.Pointed ∧ Cover g ((Desk.arrow (h.trans l)).ψ ∘ t)

/-- Facts on parameter charts. -/
class PeriodObstructions : Prop where
  away {K : IntermediateField ℚ ℂ} [IsAlgClosed K] (D : Desk K) {σ : Type} [Finite σ]
      {g : MvPolynomial σ D.A} (hg : g ≠ 0) :
    ∃ I : PeriodObstruction D σ, AwayChart I.f I.t g ∧ IsUnit (MvPolynomial.eval₂ I.f.ψ I.t g)
  soluble {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K} {σ : Type} [Finite σ]
      {J : Hall} {f : Pass J D} {t : σ → J.A} (h : Cover f t) :
    (atK f).Nonempty
  one {K : IntermediateField ℚ ℂ} [IsAlgClosed K] {D : Desk K}
      {J : Hall} {f : Pass J D} {t : Unit → J.A} (h : Cover f t) :
    ∀ᶠ ζ : K in cofinite, ∃ x ∈ atK f, J.loc x (t ()) = ζ

section

variable [PeriodObstructions] [IsAlgClosed K]

lemma PeriodObstruction.exists (D : Desk K) [Finite σ] {g : MvPolynomial σ D.A} (hg : g ≠ 0) :
    ∃ I : PeriodObstruction D σ, IsUnit (MvPolynomial.eval₂ I.f.ψ I.t g) :=
  let ⟨I, _, hi⟩ := PeriodObstructions.away D hg
  ⟨I, hi⟩

variable {f : Pass J D}

lemma Cover.exists_atK [Finite σ] {t : σ → J.A} (h : Cover f t) :
    (atK f).Nonempty :=
  PeriodObstructions.soluble h

lemma Cover.exists_atK_unit {t : Unit → J.A} (h : Cover f t) :
    ∀ᶠ ζ : K in cofinite, ∃ x ∈ atK f, J.loc x (t ()) = ζ :=
  PeriodObstructions.one h

end

variable {p : ℕ} [Fact p.Prime]
variable {e v : Type} [DecidableEq e] [Fintype e]

/-- Conclusions 1 and 2 of Lemma 8.7 on a germ in the space of markings. -/
structure Sniffs (i : ℤ) (E : Panel p J e)
    (π : (e → ℂ) →ₗ[ℂ] (v → ℂ)) (F : ℤ → Submodule ℂ (v → ℂ))
    (x : J.Mark) (U : Set J.Mark) : Prop where
  full : ∀ᶠ y in 𝓝[U] x, (E.fiber y).F (-i) = ⊤
  separate : ∀ a, (∀ᶠ y in 𝓝[U] x, a ∈ (E.fiber y).F (1-i)) → a = 0
  scalar : ∀ (m : ℤ), 0 ≤ m →
    ∀ (d : Module.End ℂ (e → ℂ)) (g : Module.End ℂ (v → ℂ)),
    (∀ a, π (d a) = g (π a)) →
    (∀ᶠ y in 𝓝[U] x, ∀ j, ∀ a ∈ (E.fiber y).F j, d a ∈ (E.fiber y).F (j-m)) →
    ∃ c : ℂ, ∀ b ∈ F (1+m-i), g b = c • b

end OAI.NumberTheory.Transcendence.PeriodBounds.PeriodDetection
