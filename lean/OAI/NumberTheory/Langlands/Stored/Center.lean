module

public import OAI.NumberTheory.Langlands.Stored.Active
public import OAI.NumberTheory.Langlands.AF.Image
public import OAI.NumberTheory.Langlands.WideA.AbelWide
public import OAI.NumberTheory.Langlands.QLinear.QLinear
import OAI.CategoryTheory.Langlands.StrictTFun.StrictBuild
import OAI.NumberTheory.Langlands.Active.ActiveMore

/-!
# Empty-support center

Empty-supported arrows can be made passive en bloc. Same objects and active operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Stored

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {N C : Ac.{u}} [Tensor N] {F : AF N C} {A : Active F} {S : Store}
    (D : Stored S A)

def centerWide : WideA F.Image where
  allows f := D.Supports ⊥ f
  zero X Y := D.supports_zero _ X Y
  add _ _ _ _ hf hg := Supports.add hf hg
  neg _ _ _ hf := Supports.neg hf
  seq _ _ _ _ _ hf hg := Supports.seq hf hg
  id X := D.supports_aid _ X
  fst X Y := D.supports_passive ⊥ (@bip.fst N X Y)
  snd X Y := D.supports_passive ⊥ (@bip.snd N X Y)
  inl X Y := D.supports_passive ⊥ (@bip.inl N X Y)
  inr X Y := D.supports_passive ⊥ (@bip.inr N X Y)

/-- Same objects as N, all empty-supported active arrows. -/
def center : Ac := D.centerWide.cat

@[instance_reducible]
def toCenter : AF N D.center :=
  D.centerWide.lift F.toImage fun _ _ f => D.supports_passive ⊥ f

/-- Return to the original object. Inverse to `D.toCenter`. -/
@[instance_reducible]
def orig (X : D.center) : N := X

/-- Underlying active arrow. -/
@[instance_reducible]
def coeArrow {X Y : D.center} (f : Mor X Y) : Mor (F (D.orig X)) (F (D.orig Y)) := f.1

variable {W X Y Z : D.center}

/-- A faithful realization. -/
@[instance_reducible]
def out : AF D.center C where
  obj X := F (D.orig X)
  map := D.coeArrow
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem supports_coeArrow (f : Mor X Y) : D.Supports ⊥ (D.coeArrow f) := f.2

theorem faithful : D.out.Faithful := fun _ _ _ _ h => Subtype.ext h

theorem center_ext {f g : Mor X Y} (h : D.coeArrow f = D.coeArrow g) : f = g := D.faithful h

def centerMk (f : Mor (F (D.orig X)) (F (D.orig Y))) (h : D.Supports ⊥ f) : Mor X Y := ⟨f, h⟩

@[instance_reducible]
def objMul (X Y : D.center) : D.center := D.toCenter (D.orig X ⊗ₒ D.orig Y)

def arrMul (f : Mor W X) (g : Mor Y Z) : Mor (D.objMul W Y) (D.objMul X Z) :=
  D.centerMk (A.map (D.coeArrow f) (D.coeArrow g))
    ((D.supports_coeArrow f).map (D.supports_coeArrow g))

theorem arrMul_map {W X Y Z : N} (f : Mor W X) (g : Mor Y Z) :
    D.arrMul (D.toCenter.map f) (D.toCenter.map g) = D.toCenter.map (f ⊗ₐ g) :=
  D.center_ext (A.map_passive f g)

private theorem map_add_l {X Y Z T : N} (f g : Mor (F X) (F Y)) (h : Mor (F Z) (F T)) :
    A.map (f + g) h = A.map f h + A.map g h := by
  rw [Active.map, A.wr_add, Mor.add_seq]; rfl

private theorem map_add_r {X Y Z T : N} (f : Mor (F X) (F Y)) (g h : Mor (F Z) (F T)) :
    A.map f (g + h) = A.map f g + A.map f h := by
  rw [Active.map, A.wl_add, Mor.seq_add]; rfl

instance : Tensor D.center where
  tObj := D.objMul
  tMap := D.arrMul
  tUnit := D.toCenter (tUnit N)
  tAssoc X Y Z := D.toCenter.iso (tAssoc (D.orig X) (D.orig Y) (D.orig Z))
  tBraid X Y := D.toCenter.iso (tBraid (D.orig X) (D.orig Y))
  tLUnit X := D.toCenter.iso (tLUnit (D.orig X))
  tRUnit X := D.toCenter.iso (tRUnit (D.orig X))
  tMap_aid X Y := by
    simpa only [← arrMul_map, AF.map_aid] using! congrArg D.toCenter.map
      (tMap_aid (D.orig X) (D.orig Y))
  add_tMap f g h := by
    exact D.center_ext (map_add_l (A := A) (D.coeArrow f) (D.coeArrow g) (D.coeArrow h))
  tMap_add f g h := by
    exact D.center_ext (map_add_r (A := A) (D.coeArrow f) (D.coeArrow g) (D.coeArrow h))
  tMap_seq f g h i := by
    exact D.center_ext (A.map_seq (D.coeArrow f) (D.coeArrow g) (D.coeArrow h)
      (D.coeArrow i) ((D.supports_coeArrow g).commute_all _))
  tAssoc_nat f g h := by
    exact D.center_ext (A.map_assoc (D.coeArrow f) (D.coeArrow g) (D.coeArrow h))
  tBraid_nat f g := by
    exact D.center_ext (((D.supports_coeArrow f).commute_all (D.coeArrow g)).braid)
  tLUnit_nat f := by
    apply D.center_ext
    have h := A.wl_unit (D.coeArrow f)
    rw [← A.aid_map] at h
    exact h
  tRUnit_nat f := by
    apply D.center_ext
    have h := A.wr_unit (D.coeArrow f)
    rw [← A.map_aid] at h
    exact h
  tPentagon W X Y Z := by
    simpa only [AF.map_seq, ← arrMul_map, AF.map_aid] using! congrArg D.toCenter.map
      (tPentagon (D.orig W) (D.orig X) (D.orig Y) (D.orig Z))
  tHexagon X Y Z := by
    simpa only [AF.map_seq, ← arrMul_map, AF.map_aid] using! congrArg D.toCenter.map
      (tHexagon (D.orig X) (D.orig Y) (D.orig Z))
  tTriangle X Y := by
    simpa only [AF.map_seq, ← arrMul_map, AF.map_aid] using! congrArg D.toCenter.map
      (tTriangle (D.orig X) (D.orig Y))
  tSymmetry X Y := by
    simpa only [AF.map_seq, AF.map_aid] using! congrArg D.toCenter.map
      (tSymmetry (D.orig X) (D.orig Y))

/-- Old passives are still passive, inclusion strict monoidal. -/
@[instance_reducible]
def into : TFun N D.center where
  toAF := D.toCenter
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat f g := by apply StrictTFun.mul_nat; exact (D.arrMul_map f g).symm
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

theorem coeArrow_tMap (f : Mor W X) (g : Mor Y Z) :
    D.coeArrow (f ⊗ₐ g) = A.map (D.coeArrow f) (D.coeArrow g) := rfl

theorem coeArrow_wr (f : Mor X Y) (Z : D.center) :
    D.coeArrow (f ▷ₐ Z) = A.wr (D.coeArrow f) (D.orig Z) :=
  A.map_aid (D.coeArrow f) _

theorem coeArrow_wl (X : D.center) (g : Mor Y Z) :
    D.coeArrow (X ◁ₐ g) = A.wl (D.orig X) (D.coeArrow g) :=
  A.aid_map _ (D.coeArrow g)

/-- Same active operations for the enlarged passive category. -/
def outer : Active D.out where
  wr f Z := A.wr f (D.orig Z)
  wr_seq f g Y := A.wr_seq f g _
  wr_add f g Y := A.wr_add f g _
  wr_passive f Y := (D.coeArrow_wr f Y).symm
  wr_natural {X X' Y Y'} f g := by
    exact ((congrArg (fun h => A.wr (X := D.orig X) f (D.orig Y) ≫ₐ h)
      (D.coeArrow_wl X' g)).trans ((D.supports_coeArrow g).commute_all f).symm.eq).trans
      (congrArg (fun h => h ≫ₐ A.wr (X := D.orig X) f (D.orig Y')) (D.coeArrow_wl X g).symm)
  wr_unit f := A.wr_unit f
  wr_assoc f Y Z := A.wr_assoc f (D.orig Y) (D.orig Z)

/-- Same storage. -/
def outerD : Stored S D.outer where
  move m {_ _} f := D.move m f
  move_one f := D.move_one f
  move_mul m n {_ _} f := D.move_mul m n f
  move_passive m {_ _} f := (D.supports_coeArrow f).fix (by
    intro r h; rw [le_bot_iff.mp h, S.act_bot, S.act_bot])
  move_seq m {_ _ _} f g := D.move_seq m f g
  move_add m {_ _} f g := D.move_add m f g
  move_wr m {_ _} f Z := D.move_wr m f (D.orig Z)
  exists_tiny' f := D.exists_tiny' f
  commute_move {_ _} h {_ _ _ _} f g := D.commute_move h f g
  inner' {_} ht {_} hm := D.inner' ht hm

instance [QLinear N] : QLinear D.center where
  isIso_nsmul_aid X n hn := by
    have h : D.toCenter.map (n • aid (D.orig X)) = n • D.toCenter.map (aid (D.orig X)) :=
      map_nsmul (D.toCenter.mapHom _ _) _ _
    simpa only [h, AF.map_aid] using!
      D.toCenter.map_isIso (QLinear.isIso_nsmul_aid (D.orig X) n hn)

end OAI.NumberTheory.Langlands.Stored
