module

public import OAI.NumberTheory.Langlands.URep.Class.UOpsDefs
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# The unit of the unitary dual
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem URep.ρ_of_dim_one (X : URep G) (h : X.dim = 1) (g : G) :
    X.ρ g = X.char g • 1 := by
  unfold URep.char
  generalize X.ρ g = M
  revert M
  rw [h]
  intro M
  ext i j
  have h0 : i = 0 := Subsingleton.elim _ _
  have h1 : j = 0 := Subsingleton.elim _ _
  simp [h0, h1, Matrix.trace]

theorem URep.act_of_dim_one (X : URep G) (h : X.dim = 1) (g : G) :
    X.act g = X.char g • 1 := by
  rw [X.act_apply, X.ρ_of_dim_one h]
  change (Matrix.toLpLinAlgEquiv 2) _ = _
  rw [map_smul, map_one]

namespace URep.Class

theorem dim_pos_of_simple {x : Class G} (h : x.Simple) : 0 < x.dim := by
  rw [dim, ← x.urep.dim_rep]
  exact FRep.Simple.dim_pos h

theorem simple_of_dim_one {x : Class G} (h : x.dim = 1) : x.Simple :=
  FRep.simple_of_dim_one (x.urep.dim_rep.trans h)

@[simp] theorem not_simple_zero : ¬(0 : Class G).Simple := by
  intro h
  simpa using dim_pos_of_simple h

@[simp] theorem simple_one : (1 : Class G).Simple :=
  simple_of_dim_one dim_one

@[simp] theorem simple_line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) :
    (line χ hu).Simple :=
  simple_of_dim_one (dim_line χ hu)

theorem rep_one : (1 : Class G).rep.Iso 1 := by
  rw [← FRep.cl_eq_iff, rep_cl, FRep.cl_one, toClass_one]

theorem rep_line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) :
    (line χ hu).rep.Iso (FRep.line χ) := by
  rw [← FRep.cl_eq_iff, rep_cl, toClass_line]

end URep.Class

namespace UDual

instance : One (UDual G) := ⟨⟨1, URep.Class.simple_one⟩⟩

instance : Inhabited (UDual G) := ⟨1⟩

@[simp] theorem val_one : (1 : UDual G).val = 1 := rfl

@[simp] theorem dim_one : (1 : UDual G).dim = 1 := URep.Class.dim_one

@[simp] theorem char_one : (1 : UDual G).char = 1 := URep.Class.char_one

theorem rep_one : (1 : UDual G).rep.Iso 1 := URep.Class.rep_one

/-- Unitary-dual element of a unitary character. -/
def line (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1) : UDual G :=
  ⟨URep.Class.line χ hu, URep.Class.simple_line χ hu⟩

variable (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1)

@[simp] theorem val_line : (line χ hu).val = URep.Class.line χ hu := rfl

@[simp] theorem dim_line : (line χ hu).dim = 1 := URep.Class.dim_line χ hu

@[simp] theorem char_line (g : G) : (line χ hu).char g = χ g :=
  URep.Class.char_line χ hu g

theorem rep_line : (line χ hu).rep.Iso (FRep.line χ) :=
  URep.Class.rep_line χ hu

@[simp] theorem ρ_one (g : G) : (1 : UDual G).ρ g = 1 := by
  apply ((1 : UDual G).urep.ρ_of_dim_one dim_one g).trans
  change (1 : UDual G).char g • _ = _
  simp

@[simp] theorem act_one (g : G) : (1 : UDual G).act g = 1 := by
  apply ((1 : UDual G).urep.act_of_dim_one dim_one g).trans
  change (1 : UDual G).char g • _ = _
  simp

theorem ρ_line (g : G) : (line χ hu).ρ g = χ g • 1 := by
  rw [← char_line χ hu g]
  exact (line χ hu).urep.ρ_of_dim_one (dim_line χ hu) g

theorem act_line (g : G) : (line χ hu).act g = χ g • 1 := by
  rw [← char_line χ hu g]
  exact (line χ hu).urep.act_of_dim_one (dim_line χ hu) g

end UDual
end OAI.NumberTheory.Langlands
