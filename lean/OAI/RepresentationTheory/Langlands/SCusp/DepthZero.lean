module

public import OAI.NumberTheory.Langlands.BZCuspidality
public import OAI.NumberTheory.Langlands.MGL.LocalDefs

/-!
# Cuspidality at depth zero
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open BZ

class DepthZero : Prop where
  /-- A cuspidal representation has no nonzero vector fixed by both the principal
  congruence subgroup of level one and the integral points of a proper unipotent
  radical (upper, binary block cut). -/
  vanishing {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (a b : ℕ) (h : a+b=n) (ha : 0 < a) (hb : 0 < b)
    {π : SmRep (MGL n K)} (hπ : Cuspidal π) {v : π}
    (hk : v ∈ π.fixed (MGL.congrK n K 1))
    (hu : v ∈ π.fixed ↑((Blocks.bin a b h).unipotent K ⊓ MGL.maxK n K)) :
    v = 0

end OAI.RepresentationTheory.Langlands.SCusp
