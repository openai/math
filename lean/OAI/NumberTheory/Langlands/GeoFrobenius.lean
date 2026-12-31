module

public import OAI.NumberTheory.Langlands.FRep.GeoLoc
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

/-!
# Chosen global Frobenius elements
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

namespace FinPlace
variable (v : FinPlace F)

/-- Arithmetic Frobenius (chosen lift). -/
def aFrob : AbsGal F := v.loc.galMap (AbsGal.aFrob v.Comp)

/-- Geometric Frobenius (chosen lift). -/
def gFrob : AbsGal F := v.loc.galMap (AbsGal.gFrob v.Comp)

theorem gFrob_eq : v.gFrob = v.aFrob⁻¹ := map_inv v.loc.galMap _

end FinPlace

namespace FRep

variable {k : Type} [Field k] (X : FRep k (AbsGal F)) (v : FinPlace F)

/-- Trace of chosen arithmetic Frobenius (intended at unramified places). -/
def aFrobTrace : k := X.char v.aFrob

/-- Trace of chosen geometric Frobenius (intended at unramified places). -/
def gFrobTrace : k := X.char v.gFrob

/-- Eigenvalues of chosen arithmetic Frobenius in the coefficient field,
with multiplicity (intended at unramified places). -/
def aFrobRoots : Multiset k := X.roots v.aFrob

/-- Eigenvalues of chosen geometric Frobenius in the coefficient field,
with multiplicity (intended at unramified places). -/
def gFrobRoots : Multiset k := X.roots v.gFrob

end FRep
end OAI.NumberTheory.Langlands
