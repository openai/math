module

public import OAI.NumberTheory.Transcendence.Deep.Artin.EB
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Betti to étale adic comparison maps

For use on cells of separated finite type schemes over algebraically
closed fields with complex embedding, where these are canonical:

* integral comparison defined by going mod pⁿ and inverting EB;
* rational comparison defined on the integral lattice by the integral comparison.

Definitions totalized (0 if the required integral map does not
exist; 0 for rational if rational Betti cohomology does not satisfy
base change). We also state targets, including existence, uniqueness
and the comparisons satisfying the base change property.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence

namespace Cell

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ)
    (p : ℕ) [Fact p.Prime] (i : ℤ)

/-- Characterization of the integral map by reductions. -/
def BETZRel (x : X.HB s ℤ i) (y : X.ETZ p i) : Prop :=
  ∀ n : ℕ, X.EB s (ZMod (p^n)) i (y n) = X.castB s i ℤ (ZMod (p^n)) x

open Classical in
def BETZ : X.HB s ℤ i →ₗ[ℤ] X.ETZ p i :=
  if h : ∃ f : X.HB s ℤ i →ₗ[ℤ] X.ETZ p i, ∀ x, X.BETZRel s p i x (f x) then h.choose else 0

theorem BETZRel_of_exists (h : ∃ f : X.HB s ℤ i →ₗ[ℤ] X.ETZ p i,
    ∀ x, X.BETZRel s p i x (f x)) (x) : X.BETZRel s p i x (X.BETZ s p i x) := by
  rw [BETZ, dite_eq_left h]
  exact h.choose_spec x

open Classical in
def BET : X.HB s ℚ i →ₗ[ℚ] X.ET p i :=
  if h : IsBaseChange ℚ (X.castB s i ℤ ℚ) then
    h.lift (((X.etTower p i).toRat.restrictScalars ℤ).comp (X.BETZ s p i))
  else 0

theorem BET_castB [HBFinite] (x) :
    X.BET s p i (X.castB s i ℤ ℚ x) =
      (X.etTower p i).toRat (X.BETZ s p i x) := by
  rw [BET, dite_eq_left (X.isBaseChange_castB s i ℤ ℚ), IsBaseChange.lift_eq]
  rfl

attribute [irreducible] BETZ BET

end Cell

/-- Singular–sheaf zigzag is an isomorphism for analytifications. -/
class ZigComparison : Prop where
  zigs {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ)
    (A : Type) [AddCommGroup A] (i : ℤ) :
    X.Zigs (SFT.anFunctor s) A i

  zig {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) (A : Type) [AddCommGroup A] :
    ((Betti.toMiddle A).app (Opposite.op (TopCat.of (X.π.An s)))).Qiso
  zag {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) (A : Type) [AddCommGroup A] :
    ((Betti.constToMiddle A).app (Opposite.op (TopCat.of (X.π.An s)))).Qiso

/-- Comparison targets. -/
class ArtinKit : Prop extends ArtinComparison, EtaleAnFacts, ZigComparison, Cell.HBFinite where
  EB {k : Type} [Field k] [IsAlgClosed k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ)
    (n : ℕ) [NeZero n] (i : ℤ) :
    Bijective (X.EB s (ZMod n) i)
  BETZ {k : Type} [Field k] [IsAlgClosed k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ)
    (p : ℕ) [Fact p.Prime] (i : ℤ) (x y) :
    X.BETZ s p i x = y ↔ X.BETZRel s p i x y
  integral {k : Type} [Field k] [IsAlgClosed k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ)
    (p : ℕ) [Fact p.Prime] (i : ℤ) :
    IsBaseChange ℤ_[p] (X.BETZ s p i)
  rational {k : Type} [Field k] [IsAlgClosed k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ)
    (p : ℕ) [Fact p.Prime] (i : ℤ) :
    IsBaseChange ℚ_[p] (X.BET s p i)

namespace Cell

variable [ArtinKit] {k : Type} [Field k] [IsAlgClosed k] (X : Cell (SchFT k)) (s : (Sp k).pt ℂ)
    (p : ℕ) [Fact p.Prime] (i : ℤ)

lemma BETZ_eq (x y) : X.BETZ s p i x = y ↔ X.BETZRel s p i x y :=
  ArtinKit.BETZ X s p i x y

lemma EB_BETZ (x) (n : ℕ) :
    X.EB s (ZMod (p^n)) i ((X.BETZ s p i x) n) = X.castB s i ℤ (ZMod (p^n)) x :=
  (X.BETZ_eq s p i x _).mp rfl n

lemma isBaseChange_BETZ : IsBaseChange ℤ_[p] (X.BETZ s p i) :=
  ArtinKit.integral X s p i

lemma isBaseChange_BET : IsBaseChange ℚ_[p] (X.BET s p i) :=
  ArtinKit.rational X s p i

end Cell
end OAI.NumberTheory.Transcendence
