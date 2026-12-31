module

public import OAI.NumberTheory.Langlands.Param.FactorDefs
public import OAI.NumberTheory.Langlands.SU2.Sym

/-!
# Parameters on products with SU(2)

We index special blocks by highest weight, so dimension multiplicity is h+1.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- External product with the h-th symmetric power of the standard representation. -/
def sp (A : Param G) (h : ℕ) : Param (G × SU2) :=
  A.box ((SU2.sym h).toParam (SU2.isContinuous_sym h))

variable (A B : Param G) (h : ℕ)

@[simp] theorem char_sp (g : G × SU2) :
    (A.sp h).char g = A.char g.1 * (SU2.sym h).char g.2 := rfl

@[simp] theorem dim_sp : (A.sp h).dim = A.dim * (h + 1) := by
  simp only [sp, dim_box, FRep.dim_toParam, SU2.dim_sym]

@[simp] theorem zero_sp : (0 : Param G).sp h = 0 := zero_box _

@[simp] theorem add_sp : (A + B).sp h = A.sp h + B.sp h :=
  add_box _ _ _

/-- The decomposition by sp blocks with irreducible multiplicity factor. -/
def spFactors (P : Param (G × SU2)) : Multiset (Param G × ℕ) :=
  P.decode (fun b => b.1.sp b.2) (fun b => b.1.Simple)

/-- Multiplicity parameter for the h-th symmetric power. -/
def multSp (P : Param (G × SU2)) (h : ℕ) : Param G :=
  (P.spFactors.map fun b => if b.2 = h then b.1 else 0).sum

end OAI.NumberTheory.Langlands.Param
