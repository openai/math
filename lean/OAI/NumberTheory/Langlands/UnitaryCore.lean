module

public import OAI.NumberTheory.Langlands.UnitaryDefs
public import OAI.NumberTheory.Langlands.Representative
public import OAI.NumberTheory.Langlands.UOpsBasic
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-!
# Unitary parameters and classes of unitary representations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ComplexConjugate

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace Param

variable {P : Param G}

theorem Unitary.rep (h : P.Unitary) : P.rep.UNITARY := h

theorem unitary_of_char {X : FRep ℂ G} (hx : X.UNITARY) (h : P.char = X.char) : P.Unitary :=
  (P.rep_iso hx.semisimple h).unitary.mpr hx

theorem unitary_of_compact [CompactSpace G] (P : Param G) : P.Unitary :=
  P.isContinuous_rep.unitary

theorem Unitary.norm_char_le (h : P.Unitary) (g : G) : ‖P.char g‖ ≤ P.dim := by
  obtain ⟨X, e⟩ := h
  rw [← char_rep, ← dim_rep, e.char, e.dim, X.char_rep, X.dim_rep]
  exact X.norm_char_le g

theorem Unitary.char_inv (h : P.Unitary) (g : G) : P.char g⁻¹ = conj (P.char g) := by
  obtain ⟨X, e⟩ := h
  rw [← char_rep, e.char, X.char_rep]
  exact X.char_inv g

end Param

namespace FRep

variable {X : FRep ℂ G}

theorem UNITARY.unitary_toParam (hu : X.UNITARY) {hc : X.IsContinuous} :
    (X.toParam hc).Unitary :=
  Param.unitary_of_char hu rfl

theorem unitary_iff_toParam (hc : X.IsContinuous) :
    X.UNITARY ↔ X.Semisimple ∧ (X.toParam hc).Unitary :=
  ⟨fun hu => ⟨hu.semisimple, hu.unitary_toParam⟩,
    fun h => (h.1.rep_toParam hc).unitary.mp h.2⟩

theorem toParam_ucl (hu : X.UNITARY) (hc : X.IsContinuous) :
    (X.ucl hu).toParam = X.toParam hc :=
  Param.ext (X.ucl_iso hu).char

end FRep

namespace URep

variable (X : URep G)

theorem rep_toParam : X.toParam.rep.Iso X.rep :=
  X.rep_UNITARY.semisimple.rep_toParam _

@[simp] theorem unitary_toParam : X.toParam.Unitary :=
  X.rep_UNITARY.unitary_toParam

@[simp] theorem simple_toParam : X.toParam.Simple ↔ X.Simple :=
  FRep.simple_toParam _

@[simp] theorem toParam_irrep (h : X.Simple) : (X.irrep h).toParam = X.toParam :=
  X.toParam_cl

namespace Class

variable (x : Class G)

theorem rep_toParam : x.toParam.rep.Iso x.rep :=
  x.urep.rep_toParam

@[simp] theorem unitary_toParam : x.toParam.Unitary :=
  x.urep.unitary_toParam

@[simp] theorem simple_toParam : x.toParam.Simple ↔ x.Simple :=
  x.urep.simple_toParam

theorem toParam_injective : Function.Injective (toParam (G := G)) := by
  intro a b h
  apply (rep_iso_iff ..).mp
  exact a.rep_toParam.symm.trans (h ▸ b.rep_toParam)

@[simp] theorem toParam_inj (y : Class G) : x.toParam = y.toParam ↔ x = y :=
  toParam_injective.eq_iff

end Class

@[simp] theorem toParam_eq_iff (Y : URep G) : X.toParam = Y.toParam ↔ X.cl = Y.cl := by
  rw [← Class.toParam_inj, toParam_cl, toParam_cl]

end URep

namespace UDual

variable (x : UDual G)

theorem rep_toParam : x.toParam.rep.Iso x.rep :=
  x.val.rep_toParam

@[simp] theorem unitary_toParam : x.toParam.Unitary :=
  x.val.unitary_toParam

@[simp] theorem simple_toParam : x.toParam.Simple :=
  x.val.simple_toParam.mpr x.simple

theorem toParam_injective : Function.Injective (toParam (G := G)) :=
  fun _ _ h => ext (URep.Class.toParam_injective h)

@[simp] theorem toParam_inj (y : UDual G) : x.toParam = y.toParam ↔ x = y :=
  toParam_injective.eq_iff

end UDual

namespace Param

variable (P : Param G)

/-- Recover the unitary class of a unitary parameter. -/
def ucl (h : P.Unitary) : URep.Class G :=
  P.rep.ucl h

@[simp] theorem toParam_ucl (h : P.Unitary) : (P.ucl h).toParam = P :=
  (P.rep.toParam_ucl h P.isContinuous_rep).trans P.toParam_rep

@[simp] theorem simple_ucl (h : P.Unitary) : (P.ucl h).Simple ↔ P.Simple :=
  P.rep.simple_ucl h

/-- Recover a member of the unitary dual from its parameter. -/
def irrep (hu : P.Unitary) (hs : P.Simple) : UDual G :=
  ⟨P.ucl hu, (P.simple_ucl hu).mpr hs⟩

@[simp] theorem toParam_irrep (hu : P.Unitary) (hs : P.Simple) :
    (P.irrep hu hs).toParam = P := P.toParam_ucl hu

theorem unitary_iff_exists : P.Unitary ↔ ∃ x : URep.Class G, x.toParam = P :=
  ⟨fun h => ⟨_, P.toParam_ucl h⟩, by rintro ⟨x, rfl⟩; exact x.unitary_toParam⟩

end Param
end OAI.NumberTheory.Langlands
