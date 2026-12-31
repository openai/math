module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesReg

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section

variable {k : Type} [CommRing k]
variable {S T : Aff k}

/-- Pullback along affine maps. -/
def Reg.pull (f : S ⟶ T) {U : affOpen S} {V : affOpen T} (h : U ≤ preimage f V) :
    Reg V →+* Reg U := Reg.map (coeff f).toRingHom h

namespace Display.Patch
variable {D E : Display k} (U : D.Patch)
variable {X Y Z : D.Test}

/-- Regular sections of a patch. -/
abbrev sections (X : D.Test) := Reg (U.on X)

/-- Pullback of sections. -/
def pull (f : X ⟶ Y) : U.sections Y →+* U.sections X :=
  Reg.pull (baseMap f) (U.map f).ge

@[simp] theorem pull_id (x : U.sections X) : U.pull (𝟙 X) x = x := by
  unfold pull Reg.pull
  generalize_proofs h
  revert h
  rw [baseMap_id]
  intro h
  change Reg.map (.id _) h x = x
  erw [Reg.map_id]
  exact Reg.res_refl_apply x

theorem pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) (z : U.sections Z) :
    U.pull f (U.pull g z) = U.pull (f ≫ g) z := by
  unfold pull Reg.pull
  erw [Reg.map_map]
  congr 2
  rw [baseMap_comp]
  rfl

@[simp] theorem pull_algebraMap (f : X ⟶ Y) (a : Y.base.unop) :
    U.pull f (algebraMap _ _ a) = algebraMap _ _ (coeff (baseMap f) a) :=
  Reg.map_algebraMap _ _ _

theorem pull_smul (f : X ⟶ Y) (a : Y.base.unop) (y : U.sections Y) :
    U.pull f (a • y) = coeff (baseMap f) a • U.pull f y :=
  Reg.map_smul _ _ _ _

theorem pull_res {V : D.Patch} (h : U ≤ V) (f : X ⟶ Y) (x : V.sections Y) :
    U.pull f (Reg.res (h Y) x) = Reg.res (h X) (V.pull f x) := by
  unfold pull Reg.pull
  erw [Reg.map_res, Reg.res_map]

theorem restrict_pull (V : E.Patch) (F : DisplayMap D E) (f : X ⟶ Y) :
    (V.restrict F).pull f = V.pull (F.map f) := by
  unfold pull Reg.pull
  congr 1
  rw [F.base_map]

end Display.Patch

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
