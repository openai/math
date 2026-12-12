module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PointTest
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtractB
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate

/-!
# Compact quotient

Specification of a bridge between the period-lattice presentation of
newform motives (as used for modular regulators) and the actual H₁ of the
compact modular curve, including a normalization in terms of
differentials at the level-point uniformization.
-/

@[expose] public section
noncomputable section
open UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular
open Cell Analytic Elliptic Groups

structure CompactQuotient (O : Orbit) (m : ℕ)
    (S : CurveModel O.level) {J : Type} [Fintype J] [DecidableEq J]
    (r : (single S.X).Frames (algebraMap ℚ ℂ) 1 J) where
  V : RSys ⊥ HT O.Ax
  W : PureWitness O m V
  point : W.PointModel
  pi : Matrix O.Ax J ℂ
  hom : ((r.arch ⊥).dual.tateTwist (archTate _) (m+1)).IsHom V pi
  surj : Function.Surjective pi.mulVec
  mem (f : O) : r.B ((W.test * pi) f) ∈ (single S.X).F (algebraMap ℚ ℂ) 1 1
  test (f : O) (z : ℍ) :
    (S.X.extractB (algebraMap ℚ ℂ) 1 ⟨_,mem f⟩).eval (pointUnif S ∘ ofComplex) z =
      (tau * f.val z) • Ext.ι (ContinuousLinearMap.id ℝ ℂ)

/-- The twisted modular homology occurs as quotient. -/
class CompactProjection : Prop where
  exists_compactQuotient (O : Orbit) (m : ℕ)
    (S : CurveModel O.level) {J : Type} [Fintype J] [DecidableEq J]
    (r : (single S.X).Frames (algebraMap ℚ ℂ) 1 J) :
    Nonempty (CompactQuotient O m S r)

end OAI.NumberTheory.Transcendence.MixedTate.Modular
