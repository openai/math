import OAI.CategoryTheory.DG.SplitRestriction
import OAI.RepresentationTheory.Graded.CobarProjection

/-!
Regular forms with commutative coefficients and their tensor decompositions.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

namespace SlotSystem

variable (L : SlotSystem J) (B : SemidirectProduct S R O) (T : DilationCharacter J)

/-- The active base change. -/
def splitSystemMap {f : x ⟶ y} (hf : Active f) :
    (L.split B y).Map (L.split B x) where
  p := (L.transition S T f).groupHom
  n := (L.transition R T f).groupHom
  g := { toFun := L.pull hf, map_one' := rfl, map_mul' := fun _ _ => rfl }
  arrow := (L.transition S T f).arrow
  inc n := by
    rw [L.transition_active S T hf, L.transition_active R T hf]
    exact funext fun i => (B.arrow.dilate (T.val f) (n (L.targetSlot hf i))).symm
  con g := by
    rw [L.transition_active S T hf]
    exact funext fun i => B.dilate_con (T.val f) (g (L.targetSlot hf i))

def restrictSplit {p : x ⟶ a} (hp : Projects p) :
    (L.split B x).Map (L.split B a) where
  p := (L.restrictSlots S hp).groupHom
  n := (L.restrictSlots R hp).groupHom
  g := { toFun := L.part hp, map_one' := rfl, map_mul' := fun _ _ => rfl }
  arrow := (L.restrictSlots S hp).arrow
  inc _ := rfl
  con _ := rfl

end SlotSystem

open GradedTensor
variable {L M : SlotSystem J} {T T' : DilationCharacter J}
    {D E : CommutativeCoefficients J}
    {f : x ⟶ y} {p : x ⟶ a}

namespace CommutativeCoefficients

abbrev CoefficientAlgebra (D : CommutativeCoefficients J) (L : SlotSystem J) (R : DilationGroup N)
    (x : J) :=
  SemidirectProduct.FormsWithCoefficients (L.dilationGroup R x) (D.dg x)

namespace SplitAction

variable (B : SemidirectProduct S R O) (d : D.SplitAction L T S)

abbrev coefficientAlgebra (x : J) : DGAlgebra ℂ (D.CoefficientAlgebra L R x) :=
  (L.split B x).coefficientDGA (d.equivariantAlgebra x)

def coefficientMap (hf : Active f) : D.CoefficientAlgebra L R x →ₐ[ℂ] D.CoefficientAlgebra L R y :=

  let _ := d
  (L.splitSystemMap B T hf).fullCEMap (D.dmap hf)

def lift (hp : Projects p) : D.CoefficientAlgebra L R a →ₐ[ℂ] D.CoefficientAlgebra L R x :=
  let _ := d
  (L.restrictSplit B hp).fullCEMap (D.dinj hp)

theorem coefficientMap_tmul (hf : Active f) (u : (L.dilationGroup R x).Form True) (v : D.A x) :
    d.coefficientMap B hf (tmul _ _ u v) =
      tmul _ _ ((L.transition R T f).forms True u) (D.map hf v) :=
  rfl

theorem lift_tmul (hp : Projects p) (u : (L.dilationGroup R a).Form True) (v : D.A a) :
    d.lift B hp (tmul _ _ u v) =
      tmul _ _ ((L.restrictSlots R hp).forms True u) (D.inj hp v) :=
  rfl

theorem coefficientMap_equiv (hf : Active f) :
    (L.splitSystemMap B T hf).Equivariant (d.act x) (d.act y) (D.map hf).toLinearMap := by
  intro g v
  change D.map hf (d.act x ((L.transition S T f).groupHom g) v) = _
  rw [L.transition_active S T hf]
  exact (d.act_map hf g v).symm

theorem lift_equiv (hp : Projects p) :
    (L.restrictSplit B hp).Equivariant (d.act a) (d.act x) (D.inj hp).toLinearMap :=
  fun g v => (d.act_inj hp g v).symm

def coefficientForms : CommutativeCoefficients J where
  A := D.CoefficientAlgebra L R
  dg := d.coefficientAlgebra B
  map := d.coefficientMap B
  dmap hf :=
    (L.splitSystemMap B T hf).dmap_fullCE (d.equivariantAlgebra _) (d.equivariantAlgebra _) (d.coefficientMap_equiv B hf) (D.dmap hf)
  inj := d.lift B
  dinj hp :=
    (L.restrictSplit B hp).dmap_fullCE (d.equivariantAlgebra _) (d.equivariantAlgebra _) (d.lift_equiv B hp) (D.dinj hp)
  map_id v := by
    induction v using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul => rw [coefficientMap_tmul,D.map_id,L.transition_id,DilationHom.forms_id]
  map_comp hf hg v := by
    induction v using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul => rw [coefficientMap_tmul,coefficientMap_tmul,coefficientMap_tmul,D.map_comp,L.transition_comp,DilationHom.forms_comp]
  inj_id v := by
    induction v using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul => rw [SplitAction.lift_tmul,D.inj_id,L.restrictSlots_id,DilationHom.forms_id]
  inj_comp hp hq v := by
    induction v using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul => rw [SplitAction.lift_tmul,SplitAction.lift_tmul,SplitAction.lift_tmul,D.inj_comp,L.restrictSlots_comp,DilationHom.forms_comp]
  scalar_of_empty hx := GradedTensor.scalar_of_scalar _ _ ((L.formsCommutativeCoefficients R T).scalar_of_empty hx) (D.scalar_of_empty hx)
  super x := (L.split B x).coefficientDGA_super (d.equivariantAlgebra x) (D.super x)
  square hf hg hp hq e v := by
    induction v using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul =>
      rw [SplitAction.lift_tmul, coefficientMap_tmul, coefficientMap_tmul, SplitAction.lift_tmul,
          D.square hf hg hp hq e,
          ← DilationHom.forms_comp, ← DilationHom.forms_comp, L.transition_square R T hf hg hp hq e]
  cuts c := GradedTensor.pair_bijective _ _
    ((L.restrictSlots R c.fst).forms True) ((L.restrictSlots R c.snd).forms True)
    (D.inj c.fst) (D.inj c.snd)
    ((L.restrictSlots R c.snd).dforms True).graded (D.dinj c.fst).graded
    (d.lift_tmul B c.fst) (d.lift_tmul B c.snd)
    ((L.formsCommutativeCoefficients R T).cuts c) (D.cuts c)

def reductiveAction : (d.coefficientForms B).Action L O where
  act x := (L.split B x).coefficientAction (D.dg x) (d.act x)
  equivariantDGA x := (L.split B x).equivariantDGA (d.equivariantAlgebra x)
  act_map hf g v :=
    ((L.splitSystemMap B T hf).fullCEMap_coefficientAction (d.coefficientMap_equiv B hf) (D.dmap hf) g v).symm
  act_inj hp g v :=
    ((L.restrictSplit B hp).fullCEMap_coefficientAction (d.lift_equiv B hp) (D.dinj hp) g v).symm

abbrev pureTensor (x : J) :
    (L.dilationGroup R x).Form True →ₗ[ℂ] D.A x →ₗ[ℂ] (d.coefficientForms B).A x :=
  tmul ((L.dilationGroup R x).algebraGrading True) (D.grading x)

theorem map_tmul (hf : Active f) (u : (L.dilationGroup R x).Form True) (v : D.A x) :
    (d.coefficientForms B).map hf (d.pureTensor B x u v) =
      d.pureTensor B y ((L.transition R T f).forms True u) (D.map hf v) :=
  rfl

theorem inj_tmul (hp : Projects p) (u : (L.dilationGroup R a).Form True) (v : D.A a) :
    (d.coefficientForms B).inj hp (d.pureTensor B a u v) =
      d.pureTensor B x ((L.restrictSlots R hp).forms True u) (D.inj hp v) :=
  rfl

theorem act_tmul (g : L.slotsAt x → G) (u : (L.dilationGroup R x).Form True) (v : D.A x) :
    (d.reductiveAction B).act x g (d.pureTensor B x u v) =
      d.pureTensor B x ((L.reductiveAction B.reductiveAction x).forms True g u)
        (d.act x (B.con ∘ g) v) :=
  rfl

/-- Insertion of coefficient-free forms. -/
def forms : (L.formsCommutativeCoefficients R T).Hom (d.coefficientForms B) where
  app _ := left _ _
  dmap x := (L.split B x).coefficientDGA_left (d.equivariantAlgebra x)
  natural {x y f} hf u := by
    change left ((L.dilationGroup R y).algebraGrading True) (D.grading y)
      ((L.transition R T f).forms True u) =
      d.coefficientMap B hf (left _ _ u)
    erw [left_apply, left_apply, coefficientMap_tmul, map_one (D.map hf)]
  inj {x a p} hp u := by
    change left ((L.dilationGroup R x).algebraGrading True) (D.grading x)
      ((L.restrictSlots R hp).forms True u) =
      d.lift B hp (left _ _ u)
    erw [left_apply, left_apply, SplitAction.lift_tmul, map_one (D.inj hp)]

theorem equivariant_forms :
    (d.forms B).Equivariant (SlotSystem.id L)
      (L.formsCommutativeCoefficientsAction B.reductiveAction T) (d.reductiveAction B) := by
  intro x g v
  change (d.reductiveAction B).act x g (d.pureTensor B x v 1) =
    d.pureTensor B x ((L.reductiveAction B.reductiveAction x).forms True g v) 1
  erw [act_tmul, (d.equivariantAlgebra x).acts.one]

theorem forms_bijective (h : Function.Bijective (algebraMap ℂ (D.A x))) :
    Function.Bijective ((d.forms B).app x) :=
  GradedTensor.left_bijective ((L.dilationGroup R x).algebraGrading True) (D.grading x) h

end SplitAction
end CommutativeCoefficients

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

abbrev SemidirectProduct.Map.dilationHom {B : SemidirectProduct S R O}
    {B' : SemidirectProduct S' R' O'} (m : B.Map B') :
    DilationHom R R' :=
  ⟨_, m.reductiveAction.dilationGroup⟩

structure SplitSystemMap (L : SlotSystem J) (T : DilationCharacter J) (B : SemidirectProduct S R O)
    (M : SlotSystem J) (T' : DilationCharacter J) (B' : SemidirectProduct S' R' O') where
  via (x : J) : (M.split B' x).Map (L.split B x)
  transition {x y : J} (f : x ⟶ y) :
    (L.transition R T f).comp (via y).dilationHom =
      (via x).dilationHom.comp (M.transition R' T' f)
  restrictSlots {x y : J} {f : x ⟶ y} (h : Projects f) :
    (L.restrictSlots R h).comp (via x).dilationHom =
      (via y).dilationHom.comp (M.restrictSlots R' h)

open GradedTensor
variable {L M : SlotSystem J} {T T' : DilationCharacter J}
    {D E : CommutativeCoefficients J}
    {f : x ⟶ y} {p : x ⟶ a}
variable {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}

namespace SplitSystemMap

variable (w : SplitSystemMap L T B M T' B')

abbrev pull (x : J) := (w.via x).p

def intertwinesAlong (T : DilationCharacter J) (u : L.Hom M) (m : B'.Map B) :
    SplitSystemMap L T B M T B' where
  via x := .pi fun i => m.comp (.eval _ (u.app x i))
  transition := (SystemMap.intertwinesAlong T u m.dilationHom).transition
  restrictSlots := (SystemMap.intertwinesAlong T u m.dilationHom).restrictSlots

def id (L : SlotSystem J) (T : DilationCharacter J) (B : SemidirectProduct S R O) :
    SplitSystemMap L T B L T B where
  via _ := .id _
  transition _ := rfl
  restrictSlots _ := rfl

end SplitSystemMap

namespace CommutativeCoefficients.Hom

variable (φ : D.Hom E) (w : SplitSystemMap L T B M T' B')

def coefficientFormsAt (x : J) :
    D.CoefficientAlgebra L R x →ₐ[ℂ] E.CoefficientAlgebra M R' x :=
  (w.via x).fullCEMap (φ.dmap x)

theorem coefficientFormsAt_tmul (u : (L.dilationGroup R x).Form True) (v : D.A x) :
    φ.coefficientFormsAt w x (tmul _ _ u v) =
      tmul _ _ ((w.via x).dilationHom.forms True u) (φ.app x v) :=
  rfl

variable {d : D.SplitAction L T S} {e : E.SplitAction M T' S'}

abbrev CompatibleWithCoefficients (φ : D.Hom E) (w : SplitSystemMap L T B M T' B')
    (d : D.SplitAction L T S) (e : E.SplitAction M T' S') : Prop :=
  φ.SplitEquivariant (fun x => w.pull x) d e

theorem equiv (h : φ.CompatibleWithCoefficients w d e) (x : J) :
    (w.via x).Equivariant (d.act x) (e.act x) (φ.app x).toLinearMap :=
  fun g v => (h x g v).symm

def coefficientForms (h : φ.CompatibleWithCoefficients w d e) :
    (d.coefficientForms B).Hom (e.coefficientForms B') where
  app := φ.coefficientFormsAt w
  dmap x :=
    (w.via x).dmap_fullCE (d.equivariantAlgebra x) (e.equivariantAlgebra x) (φ.equiv w h x) (φ.dmap x)
  natural {x y f} hf u := by
    change D.CoefficientAlgebra L R x at u
    change φ.coefficientFormsAt w y (d.coefficientMap B hf u) = e.coefficientMap B' hf
      (φ.coefficientFormsAt w x u)
    induction u using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul =>
      rw [d.coefficientMap_tmul, coefficientFormsAt_tmul, coefficientFormsAt_tmul,
          e.coefficientMap_tmul, φ.natural,
        ← DilationHom.forms_comp, ← DilationHom.forms_comp, w.transition]
  inj {x y p} hp u := by
    change D.CoefficientAlgebra L R y at u
    change φ.coefficientFormsAt w x (d.lift B hp u) = e.lift B' hp (φ.coefficientFormsAt w y u)
    induction u using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul =>
      rw [d.lift_tmul, coefficientFormsAt_tmul, coefficientFormsAt_tmul, e.lift_tmul, φ.inj,
        ← DilationHom.forms_comp, ← DilationHom.forms_comp, w.restrictSlots]

variable {O₂ : CoordinateRing G} {B₂ : SemidirectProduct S' R' O₂}

theorem equivariant_coefficientForms (w : SplitSystemMap L T B M T' B₂) (u : L.Hom M)
    (g : ∀ x v, (w.via x).g v = v ∘ u.app x) (h : φ.CompatibleWithCoefficients w d e) :
    (φ.coefficientForms w h).Equivariant u (d.reductiveAction B) (e.reductiveAction B₂) := by
  intro x v a
  rw [← g]
  exact ((w.via x).fullCEMap_coefficientAction (φ.equiv w h x) (φ.dmap x) v a).symm

variable {e₀ : E.SplitAction L T S}

def coefficientFormsCoeff (B : SemidirectProduct S R O)
    (h : φ.SplitEquivariant (fun _ v => v) d e₀) :
    (d.coefficientForms B).Hom (e₀.coefficientForms B) :=
  φ.coefficientForms (SplitSystemMap.id L T B) h

theorem coefficientFormsCoeff_pureTensor (B : SemidirectProduct S R O)
    (h : φ.SplitEquivariant (fun _ v => v) d e₀) (u : (L.dilationGroup R x).Form True) (v : D.A x) :
    (φ.coefficientFormsCoeff B h).app x (d.pureTensor B x u v) =
      e₀.pureTensor B x u (φ.app x v) := by
  change e₀.pureTensor B x ((DilationHom.id _).forms True u) (φ.app x v) = _
  rw [DilationHom.forms_id]

theorem equivariant_coefficientFormsCoeff (B : SemidirectProduct S R O)
    (h : φ.SplitEquivariant (fun _ v => v) d e₀) :
    (φ.coefficientFormsCoeff B h).Equivariant (SlotSystem.id L) (d.reductiveAction B)
      (e₀.reductiveAction B) :=
  φ.equivariant_coefficientForms _ _ (fun _ _ => rfl) _

end CommutativeCoefficients.Hom

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex Algebraic OAI.CategoryTheory.DG _root_.CategoryTheory

universe u u' v v'
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {I : Type u'} [Category.{v'} I] [HasProjections I]
  {F : I ⥤ J} (s : PreservesCuts F)

def SlotSystem.onCutPreserving (L : SlotSystem J) (s : PreservesCuts F) : SlotSystem I where
  slotsAt x := L.slotsAt (F.obj x)
  loc f := L.loc (F.map f)
  loc_id x := by rw [F.map_id,L.loc_id]
  loc_comp f g x := by rw [F.map_comp,L.loc_comp]
  active h := L.active (s.active h)
  projects h := L.projects (s.projects h)
  cuts c := L.cuts (s.cuts c)
  empty_of_empty h := L.empty_of_empty (s.blank _ h)

def DilationCharacter.onCutPreserving (T : DilationCharacter J) (s : PreservesCuts F) :
    DilationCharacter I where
  val f := T.val (F.map f)
  mul f g := by rw [F.map_comp,T.mul]
  proj h := T.proj (s.projects h)

end

end OAI.RepresentationTheory.Graded
