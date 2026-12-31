module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Box
public import OAI.NumberTheory.Langlands.LocalMaps
public import OAI.NumberTheory.Langlands.MotionArc.Arc

/-!
# Field transfers on isobaric sums

Includes tensor induction as in P6 revision.
-/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (f : F →+* E)

namespace Isobar

/-- Solve prescribed-local-parameters problem, totalized. -/
def ofParams (P : ParamFamily.Actual F) : Isobar F :=
  Classical.epsilon fun A ↦ A.params = P

/-- Existence (with rank); uniqueness already by the parameters at finite places. -/
structure Solves (A : Isobar F) (P : ParamFamily.Actual F) : Prop where
  params : A.params = P
  unique (B : Isobar F) : (∀ v, B.params.finite v = P.finite v) → B = A

lemma Solves.rank {A : Isobar F} {P : ParamFamily.Actual F} (h : A.Solves P) :
    A.rank = P.dim := congrArg (·.dim) h.params

def bc (A : Isobar F) : Isobar E := ofParams (A.params.bc (f := f) default)

def ai (B : Isobar E) : Isobar F := ofParams (B.params.ind (f := f) default)

def ti (B : Isobar E) : Isobar F := ofParams (B.params.tind (f := f) default)

end Isobar

namespace Fun

open Isobar

/-- P6 fun:base and fun:tensor-local (except multiplicity); fun:adjunction, field part. -/
structure Base : Prop where
  bc (A : Isobar F) (b : LocalMaps f) : (A.bc f).Solves (A.params.bc b)
  ai (B : Isobar E) (b : LocalMaps f) : (B.ai f).Solves (B.params.ind b)
  ti (B : Isobar E) (b : LocalMaps f) : (B.ti f).Solves (B.params.tind b)
  bc_dual (A : Isobar F) : A.dual.bc f = (A.bc f).dual
  ai_dual (B : Isobar E) : B.dual.ai f = (B.ai f).dual
  ti_dual (B : Isobar E) : B.dual.ti f = (B.ti f).dual
  adj (A : Isobar F) (B : Isobar E) : (A.bc f).pairing B = A.pairing (B.ai f)
  projection (A : Isobar F) (B : Isobar E) :
    ((A.bc f).box B).ai f = A.box (B.ai f)

variable [HasCoeff K] {ι : ClosureHom ℚ F} {κ : ClosureHom ℚ E}

/-- Coefficient and multiplicity formulas anywhere along a motion arc. -/
structure BaseCoeff (a : MotionArc K ι κ) : Prop where
  bc (A : Isobar F) :
    (A.bc a.f.base).HasCoefficient ((A.globalParam K ι).comp a.map)
  ai (B : Isobar E) :
    (B.ai a.f.base).HasCoefficient ((B.globalParam K κ).ind a.map)
  ti (B : Isobar E) :
    (B.ti a.f.base).HasCoefficient ((B.globalParam K κ).tind a.map)

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
