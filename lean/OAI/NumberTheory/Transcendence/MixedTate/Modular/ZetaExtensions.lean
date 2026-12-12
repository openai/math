module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Lift
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PathLift
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.UnitSequence
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Arithmetic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Matrix Groups

abbrev AQ := ASys ratInC ⊥
abbrev ar := IsArNori ratInC ⊥
abbrev hg := MumfordTate.hodgeGauge ratInC

variable {O : Orbit} {m : ℕ}

abbrev arH {a : Type} [DecidableEq a] [Fintype a] (X : AQ a) : RSys ⊥ HT a :=
  X.restrict ⊥ hg

/-- Twisted modular homology in arithmetic Nori motives,
in adapted coordinates and with the period-lattice identification.
After base change we require it belongs to the subcategory generated
by 1-motives. -/
structure HomologyData (O : Orbit) (m : ℕ) where
  V : AQ O.Ax
  nori : ar V
  one : NOne V.geom
  W : PureWitness O m (arH V)
  point : W.PointModel

/-- An extension by modular homology, in arithmetic Nori motives.
`S` gives the exact sequence with the unit as quotient. -/
structure UnitExtension (H : HomologyData O m) where
  n : Type
  [dec : DecidableEq n]
  [fin : Fintype n]
  E : AQ n
  nori : ar E
  S : H.V.UnitSequence E

attribute [instance] UnitExtension.dec UnitExtension.fin

variable {H : HomologyData O m}

/-- Exact calibration (as in ML) at x, for one regulator value. -/
def UnitExtension.Calibrated (U : UnitExtension H) (x : O → ℂ) : Prop :=
  ∃ u, U.S.HasValue hg u ∧ H.W.ExactFormula x u

/-- Properties of the regulator and applicability of the packet setup,
for any extension by such modular homology. -/
structure ExtensionFacts (U : UnitExtension H) : Prop where
  /-- There is a real Betti lift as in §1 of Paper four. -/
  real : ∃ b, U.S.RealLift b
  filtered : ∃! a, U.S.FilteredLift hg a
  rational {a} : U.S.FilteredLift hg a → IsRationalPoint ℚ a
  value {a b} : U.S.FilteredLift hg a → U.S.RealLift b →
    ∃! u, U.S.ι *ᵥ u = (U.E.P⁻¹).val *ᵥ a - b
  /-- The regulator has real entries on the plus coordinates and
  imaginary on the minus coordinates. -/
  conjugate {u} : U.S.HasValue hg u → O.c.val *ᵥ u = starRingEnd ℂ ∘ u
  values {u} : U.S.HasValue hg u → ∀ v, U.S.HasValue hg v ↔
      IsRationalPoint ℚ (v-u) ∧ v ∘ Sum.inr = u ∘ Sum.inr
  /-- If calibrated, the possible values do **not** depend on the
  particular arithmetic Nori extension. -/
  intrinsic {x} : U.Calibrated x → ∀ u, U.S.HasValue hg u ↔
      H.W.ExactFormula x u ∧
      MumfordTate.ArchGeometric ⊥ ((arH H.V).centeredExtension u)
  minus {x u} : U.Calibrated x → H.W.MinusGenerator x → U.S.HasValue hg u →
    ∃ A : GL O ℂ, IsRationalPoint qbar A ∧
      A.val *ᵥ (u ∘ Sum.inr) = (tau ^ wt m) • (O.L m)
  /-- Coverage by good packets, for **any** basis giving the
  plus coordinates. Also after base change, as Nori motive. -/
  cover {u} : U.S.HasValue hg u →
    (∃ A : GL O ℂ, IsRationalPoint qbar A ∧
      A.val *ᵥ (u ∘ Sum.inr) = (tau ^ wt m) • (O.L m)) →
    ∀ F : GL O ℂ, IsRationalPoint ℚ F →
      ∃ p : Packet O m, p.plus = F.val *ᵥ (u ∘ Sum.inl) ∧
        p.Good ∧ ∃ L : p.Lift, L.E.Isomorphic U.E.geom

/-- The modular zeta extension theorem used as an identification. -/
structure ZetaExtensions : Prop where
  data (O : Orbit) (m : ℕ) : Nonempty (HomologyData O m)
  generators {O : Orbit} {m : ℕ} (H : HomologyData O m) (x : O → ℂ) :
    H.W.MinusGenerator x ↔ IsRationalPoint ℚ x ∧ x ≠ 0
  existence {O : Orbit} {m : ℕ} (H : HomologyData O m) (x : O → ℂ) :
    H.W.MinusGenerator x →
    ∃ U : UnitExtension H, U.Calibrated x ∧ RegPathTest.Generate U.E.geom
  facts {O : Orbit} {m : ℕ} {H : HomologyData O m} (U : UnitExtension H) : ExtensionFacts U

end OAI.NumberTheory.Transcendence.MixedTate.Modular
