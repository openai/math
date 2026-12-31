module

public import OAI.NumberTheory.Langlands.ParamBasic
public import OAI.NumberTheory.Langlands.FRep.Fixed

/-!
# Fixed spaces on parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] (P : Param G) (S : Subgroup G)

/-- Dimension of invariants on a semisimple representative. -/
def fixedDim : ℕ := P.rep.fixedDim S

/-- Restriction of a semisimple representative is trivial here. -/
def TrivialOn : Prop := S ≤ P.rep.ρ.ker

/-- Parameter on invariants. -/
def fixed [S.Normal] : Param G :=
  (P.rep.fixed S).toParam (P.isContinuous_rep.sub (P.rep.fixedSubrep S))

@[simp] theorem dim_fixed [S.Normal] : (P.fixed S).dim = P.fixedDim S :=
  FRep.dim_toParam _

theorem char_fixed [S.Normal] : (P.fixed S).char = (P.rep.fixed S).char := rfl

@[simp] theorem fixedDim_rep : P.rep.fixedDim = P.fixedDim := rfl

theorem fixedDim_le : P.fixedDim S ≤ P.dim :=
  P.rep.fixedDim_le S

theorem fixedDim_eq_dim : P.fixedDim S = P.dim ↔ P.TrivialOn S :=
  P.rep.fixedDim_eq_dim S

theorem TrivialOn.fixed {P : Param G} {S : Subgroup G} [S.Normal] (h : P.TrivialOn S) :
    P.fixed S = P :=
  ext ((P.rep.fixed_iso_of_le S h).char.trans P.char_rep)

theorem fixed_eq_self [S.Normal] : P.fixed S = P ↔ P.TrivialOn S := by
  refine ⟨fun e => (P.fixedDim_eq_dim S).mp ?_, TrivialOn.fixed⟩
  rw [← dim_fixed, e]

end OAI.NumberTheory.Langlands.Param
