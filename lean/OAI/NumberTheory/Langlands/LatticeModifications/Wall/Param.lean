module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
public import OAI.NumberTheory.Langlands.AG.VDivReal

/-!
# Vertical divisors on models
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open CategoryTheory AG

variable {R : Roster} {S : Shape R}

def Layer.param (O : Layer S) (T : Trait S) : Parameter (O.reframe T).gd where
  val x := core.proj R.p _ (O.t.app x)
  map φ x := by
    rw [O.t.naturality]
    exact congrArg (fun h ↦ h.hom (O.t.app x)) (core.map_proj R.p φ).symm
  inv := by
    rintro A _ _ a ⟨rfl,rfl⟩
    exact congrArg (core.proj R.p A).hom (O.t_lift ..).symm

namespace Farm

variable {O : Layer S} (M : Farm O)

def param : Parameter M.gd where
  val x := core.proj R.p _ (M.t.app x)
  map φ x := by
    rw [M.t.naturality]
    exact congrArg (fun h ↦ h.hom (M.t.app x)) (core.map_proj R.p φ).symm
  inv := by
    rintro A _ _ a ⟨rfl,rfl⟩
    exact congrArg (core.proj R.p A).hom (M.invariant a).symm

lemma param_sp {A} (x : M.special.space A) :
    M.param.val (M.spIncl.app x) = 0 := by
  change core.proj R.p A (M.t.app (M.spIncl.app x)) = 0
  rw [M.t_spIncl]
  exact (core.proj R.p A).hom.map_zero

def cl : VDivR M.param →ₗ[ℝ] EPicR M.special.gd :=
  (EPicR.pull M.gdSp).comp VDivR.cls

@[simp] lemma cl_scalar : M.cl (VDivR.scalar _) = 0 := by simp [cl]

end Farm

namespace Model

variable {O : Layer S} {T : Trait S} (M : Model O T)

def param : Parameter M.gd where
  val x := (O.param T).val (M.map.app x)
  map φ x := by rw [(O.param T).map,M.map.naturality]
  inv h := (O.param T).inv (h.push M.gdMap)

lemma param_sp {A} (x : M.special.space A) :
    M.param.val (M.spIncl.app x) = 0 := by
  change (O.param T).val (M.map.app x.val.1) = 0
  rw [x.2]
  change core.proj R.p A (O.t.app x.val.2.val) = 0
  rw [x.val.2.2]
  exact (core.proj R.p A).hom.map_zero

def gdSp : GD.Map M.special.gd M.gd M.spIncl := M.equivariant_spIncl.map

/-- Class on the special fiber of the vertical line. -/
def cl : VDivR M.param →ₗ[ℝ] EPicR M.special.gd :=
  (EPicR.pull M.gdSp).comp VDivR.cls

@[simp] lemma cl_scalar : M.cl (VDivR.scalar _) = 0 := by simp [cl]

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
