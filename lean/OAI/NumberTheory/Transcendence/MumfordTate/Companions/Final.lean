module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.CoeffDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PairGen
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Groups Deep AlgebraicGeometry Matrix

variable (pp : PP) (K : IntermediateField ℚ ℂ)

/-- Smooth projective cohomology with a Tate twist, weight `w`. -/
def Projective (w : ℤ) : Pred K := fun {n} _ _ X =>
  ∃ (A : SchFT K) (i a : ℤ) (r : (Cell.single A).Frames (algebraMap K ℂ) i n),
    Smooth A.π ∧ IsProjective A.π ∧ i - 2 * a = w ∧
    (r.sys pp K).tateTwist (tateSys.base bot_le) a = X

variable {K}

/-- Further coefficient properties.

Over qbar, objects already defined over a number field. Locally, Galois
matrices over a finite extension.
-/
structure FieldBounds (geo gen : Pred K) : Prop where
  global_iff {n : FI} (U : Fam (Tag K) n) :
    Obj geo qbar U ↔ ∃ E : IntermediateField ℚ ℂ, NumberField E ∧ Obj geo E U
  local_bound {n : FI} {p} (j : Idn p)
    {r : Fam (GK K) n} (hr : Origin gen j r) :
    ∃ k : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] k ∧
      ∀ g a b, j.symm ((r g).val a b) ∈ k

variable (K)

/-- The two companions theorems, for fixed base number field. -/
structure Package [NumberField K] : Prop where
  adequacy : Adequacy (Geometric pp K) (sysRule pp K).PairGen
  tate : Geometric pp K (tateSys.base bot_le)
  extension {k k' : IntermediateField ℚ ℂ} (h : k ≤ k')
    {n : FI} {U : Fam (Tag K) n} :
    Obj (Geometric pp K) k U → Obj (Geometric pp K) k' U
  fields : FieldBounds (Geometric pp K) (sysRule pp K).PairGen
  simple : SimpleConclusions (Geometric pp K) (sysRule pp K).PairGen (Projective pp K)
  coeff (E : IntermediateField ℚ ℂ) [NumberField E] : CoeffConclusions (Geometric pp K) E
  parameter : ParameterConclusions (Geometric pp K) (sysRule pp K).PairGen

def Claims : Prop :=
  ∀ K : IntermediateField ℚ ℂ, ∀ [NumberField K], Package pp K

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
