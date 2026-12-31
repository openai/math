module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalFixedAPI
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.ED.AnomalyDefs

/-! # Minimal renewal evidence -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace


variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {t : Tape P L}
variable {d : Type} [Fintype d]
variable {close : Bool}

/-- One renewed tape for the given vector list, retaining minimal data:
pencil plus short-slot evaluations for positive-mass test profiles. -/
structure Audible (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (v : (d → ℂ) →ₗ[ℂ] m.height s close)
    (w : ℝ) (D : Set (Width d)) (T : Diagram d R.B) : Prop where
  pencil : IsPencil s.target D T
  zero : 0 ∈ D
  pos {W} : W ∈ D → 0 < w + score v W
  open_ : Upper (completed D)
  hears {f} : l.RegularLSC f → l.SlotOK 0 f → 0 < f.mass → f.mass < w →
    ∃ (S : Diagram d R.B) (a : ∀ W, Mor (T W) (S W)),
      s.Horizontal S ∧
      (∀ x, (f.mass : ℂ) • s.vec S x =
        (show m.height s close from f.mean (m.heightRep s close) (v x)).val) ∧
      T.Natural S D a ∧
      ∀ W ∈ D, ∃ (X : Pennant P L G)
          (i : IsoA (T W) (X.T w).inB) (j : IsoA (S W) (X.slot w f).inB),
        (∃ n, l.UnitPhase n ∧ X.label.UnitPhase n) ∧
        X.shift = score v W ∧ a W ≫ₐ j.hom = i.hom ≫ₐ (show Mor (X.T w).inB _ from X.eval w f)

/-- Extension to the completed domain, unique up to iso there. -/
def Boosts (s : Scalar R) (D : Set (Width d)) (T T' : Diagram d R.B) : Prop :=
  IsPencil s.target (completed D) T' ∧ T.IsoOn T' D

/-- Tape form is exactly the prescribed form. -/
structure Clear (m : PrimeMotion P G) (s : Scalar R)
    (v : (d → ℂ) →ₗ[ℂ] m.height s close)
    (w : ℝ) (D : Set (Width d)) (T : Diagram d R.B) : Prop where
  vertical : s.Vertical D T
  rank {W} : W ∈ D → brank (T W) = w + score v W
  gram (x y) : vgram D T x y = ⟪v y, v x⟫_ℂ
  omega (x y) : s.vomega D T x y = s.omega (v x) (v y)

end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
