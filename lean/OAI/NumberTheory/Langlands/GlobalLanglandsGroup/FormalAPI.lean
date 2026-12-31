module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
public import OAI.NumberTheory.Langlands.Param.FiniteLDefs
public import OAI.NumberTheory.Langlands.FiniteRS.PairDefs
public import OAI.NumberTheory.Langlands.SphericalClassification

/-!
# Formal properties of a weak correspondence

Statements including pair L (loc:classification), before epsilon.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open BZ FiniteRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Properties available for a correspondence defined from any `ScRec`. -/
structure IsRec (f : Irr K → Param (LocalWeil K × SU2)) : Prop where
  bijective : Function.Bijective f
  dim (π : Irr K) : (f π).dim = π.rank
  dual (π : Irr K) : f π.dual = (f π).dual
  det (π : Irr K) (g : LocalWeil K × SU2) :
    (f π).det g = π.central (LocalWeil.classGeom K g.1)
  blocks {π : Irr K} {b : Multiset (Irr K)} (h : π.blocks = b.bind Irr.blocks) :
    f π = (b.map f).sum
  twist (π : Irr K) (χ : LocalChar K) :
    f (π.twist χ) = f π * χ.toParam.sp 0
  ofChar (χ : LocalChar K) :
    f (.ofChar χ) = χ.toParam.sp 0
  roots (π τ : Irr K) : (f π * f τ).eulerRoots = pairRoots π τ
  unitary (π : Irr K) : (f π).Unitary ↔ π.Tempered
  unramified (π : Irr K) : (f π).Unramified ↔ π.Spherical
  satake {π : Irr K} (h : π.Spherical) : (f π).eulerRoots = π.satake

lemma IsRec.L {f : Irr K → Param (LocalWeil K × SU2)} (h : IsRec f) (π τ : Irr K) :
    (f π * f τ).L = pairL π τ := by rw [Param.L, h.roots]; rfl

class ScRec.Formal (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] : Prop where
  isRec (r : ScRec K) : IsRec r.extend
  usc (r : ScRec K) (σ : UPCusp K) :
    r.extend σ.toIrr = (r.equiv σ).toParam.sp 0
  seg (r : ScRec K) (s : Seg K) : r.extend s.st = r.block s
  weilPart (r : ScRec K) (π : Irr K) :
    (r.extend π).weilPart =
      (π.support.map (fun l => (r.equiv l.base).toParam.twist l.exp)).sum

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
