module

public import OAI.NumberTheory.Langlands.AbelPi
public import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild

/-! # Tensor on product categories -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

variable {I : Type*} {C : I → Ac} {D : Ac}

section
variable [∀ i, SemTensor (C i)] [SemTensor D]

instance : SemTensor (Ac.pi C) where
  tObj X Y := Ac.piObj fun i => X i ⊗ₒ Y i
  tMap f g := Ac.piMor fun i => f.coord i ⊗ₐ g.coord i
  tMap_aid X Y := Mor.pi_ext fun i => tMap_aid (X i) (Y i)
  tMap_seq f f' g g' := Mor.pi_ext fun i =>
    tMap_seq (f.coord i) (f'.coord i) (g.coord i) (g'.coord i)
  add_tMap f f' g := Mor.pi_ext fun i => add_tMap (f.coord i) (f'.coord i) (g.coord i)
  tMap_add f g g' := Mor.pi_ext fun i => tMap_add (f.coord i) (g.coord i) (g'.coord i)
  tAssoc X Y Z := Ac.piIso fun i => tAssoc (X i) (Y i) (Z i)
  tBraid X Y := Ac.piIso fun i => tBraid (X i) (Y i)
  tAssoc_nat f g h := Mor.pi_ext fun i => tAssoc_nat (f.coord i) (g.coord i) (h.coord i)
  tBraid_nat f g := Mor.pi_ext fun i => tBraid_nat (f.coord i) (g.coord i)
  tPentagon W X Y Z := Mor.pi_ext fun i => tPentagon (W i) (X i) (Y i) (Z i)
  tSymmetry X Y := Mor.pi_ext fun i => tSymmetry (X i) (Y i)
  tHexagon X Y Z := Mor.pi_ext fun i => tHexagon (X i) (Y i) (Z i)

variable (C) in
@[instance_reducible]
def Ac.evalST (i : I) : STFun (Ac.pi C) (C i) where
  toAF := Ac.eval C i
  mul _ _ := IsoA.refl _
  mul_nat _ _ := by apply StrictTFun.mul_nat; rfl
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl

@[instance_reducible]
def STFun.pi (F : ∀ i, STFun D (C i)) : STFun D (Ac.pi C) where
  toAF := AF.pi fun i => (F i).toAF
  mul X Y := Ac.piIso fun i => (F i).mul X Y
  mul_nat f g := Mor.pi_ext fun i => (F i).mul_nat f g
  assoc X Y Z := Mor.pi_ext fun i => (F i).assoc X Y Z
  braid X Y := Mor.pi_ext fun i => (F i).braid X Y

@[instance_reducible]
def STFun.piMap {D : I → Ac} [∀ i, SemTensor (D i)] (F : ∀ i, STFun (C i) (D i)) :
    STFun (Ac.pi C) (Ac.pi D) where
  toAF := AF.piMap fun i => (F i).toAF
  mul X Y := Ac.piIso fun i => (F i).mul (X i) (Y i)
  mul_nat f g := Mor.pi_ext fun i => (F i).mul_nat (f.coord i) (g.coord i)
  assoc X Y Z := Mor.pi_ext fun i => (F i).assoc (X i) (Y i) (Z i)
  braid X Y := Mor.pi_ext fun i => (F i).braid (X i) (Y i)

end

variable [∀ i, Tensor (C i)] [Tensor D]

instance : Tensor (Ac.pi C) where
  tUnit := Ac.piObj fun i => tUnit (C i)
  tLUnit X := Ac.piIso fun i => tLUnit (X i)
  tRUnit X := Ac.piIso fun i => tRUnit (X i)
  tLUnit_nat f := Mor.pi_ext fun i => tLUnit_nat (f.coord i)
  tRUnit_nat f := Mor.pi_ext fun i => tRUnit_nat (f.coord i)
  tTriangle X Y := Mor.pi_ext fun i => tTriangle (X i) (Y i)

variable (C) in
@[instance_reducible]
def Ac.evalT (i : I) : TFun (Ac.pi C) (C i) where
  toSTFun := Ac.evalST C i
  unit := IsoA.refl _
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

@[instance_reducible]
def TFun.pi (F : ∀ i, TFun D (C i)) : TFun D (Ac.pi C) where
  toSTFun := STFun.pi fun i => (F i).toSTFun
  unit := Ac.piIso fun i => (F i).unit
  lunit X := Mor.pi_ext fun i => (F i).lunit X
  runit X := Mor.pi_ext fun i => (F i).runit X

@[instance_reducible]
def TFun.piMap {D : I → Ac} [∀ i, Tensor (D i)] (F : ∀ i, TFun (C i) (D i)) :
    TFun (Ac.pi C) (Ac.pi D) where
  toSTFun := STFun.piMap fun i => (F i).toSTFun
  unit := Ac.piIso fun i => (F i).unit
  lunit X := Mor.pi_ext fun i => (F i).lunit (X i)
  runit X := Mor.pi_ext fun i => (F i).runit (X i)

end OAI.NumberTheory.Langlands
