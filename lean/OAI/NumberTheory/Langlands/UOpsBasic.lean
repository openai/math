module

public import OAI.NumberTheory.Langlands.CompactURep
import Mathlib.RepresentationTheory.Irreducible

/-!
# Constructors for unitary classes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G]

-- Local helper to keep dependencies minimal.
private theorem simple_iff {X Y : FRep ℂ G} (h : X.Iso Y) : X.Simple ↔ Y.Simple := by
  obtain ⟨e⟩ := h
  change Representation.IsIrreducible X.ρ ↔ Representation.IsIrreducible Y.ρ
  simp only [Representation.irreducible_iff_isSimpleModule_asModule]
  exact (LinearEquiv.ofBijective
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap)
    e.toLinearEquiv.bijective).isSimpleModule_iff

variable [TopologicalSpace G]

namespace FRep

/-- Class of an unitarizable representation. -/
def ucl (X : FRep ℂ G) (h : X.UNITARY) : URep.Class G :=
  ⟨X.cl, X.out_cl.unitary.mpr h⟩

@[simp]
lemma toClass_ucl (X : FRep ℂ G) (h : X.UNITARY) : (X.ucl h).toClass = X.cl := rfl

lemma ucl_iso (X : FRep ℂ G) (h : X.UNITARY) : (X.ucl h).rep.Iso X :=
  (X.ucl h).rep_iso.trans X.out_cl

@[simp]
lemma simple_ucl (X : FRep ℂ G) (h : X.UNITARY) : (X.ucl h).Simple ↔ X.Simple :=
  simple_iff (X.ucl_iso h)

end FRep

namespace URep

lemma toClass_cl (X : URep G) : X.cl.toClass = X.rep.cl := rfl

@[simp]
lemma simple_cl (X : URep G) : X.cl.Simple ↔ X.Simple :=
  X.rep.simple_ucl X.rep_UNITARY

/-- The unitary-dual element determined by a simple representation. -/
def irrep (X : URep G) (h : X.Simple) : UDual G :=
  ⟨X.cl, X.simple_cl.mpr h⟩

@[simp]
lemma irrep_val (X : URep G) (h : X.Simple) : (X.irrep h).val = X.cl := rfl

lemma irrep_iso (X : URep G) (h : X.Simple) : (X.irrep h).rep.Iso X.rep :=
  X.cl_iso

namespace Class

lemma toClass_injective : Function.Injective (toClass (G := G)) :=
  fun _ _ ↦ ext

lemma rep_iso_iff (x y : Class G) : x.rep.Iso y.rep ↔ x = y := by
  rw [← FRep.cl_eq_iff, rep_cl, rep_cl, toClass_injective.eq_iff]

lemma simple_toClass (x : Class G) : x.toClass.Simple ↔ x.Simple :=
  simple_iff x.rep_iso.symm

end Class

end URep

end OAI.NumberTheory.Langlands
