import OAI.RepresentationTheory.Graded.KoszulTransfer

/-!
Restricting charged diagrams and their actions to a subset of slots.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace SemidirectProduct
variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

variable (B : SemidirectProduct S R O)

def translationAction : RationalRep S.O R.O :=
  RationalRep.pull (fun p y => B.tail (B.inc y * p))
    (B.reg_tail.comp (S.regular.reg_mul.comp ((B.arrow.reg.comp IsRegular.snd).pair IsRegular.fst)))
    (by simp)
    (by intro p q y; rw [← mul_assoc, B.tail_mul, B.tail_mul (B.inc (B.tail _)), tail_inc])

@[simp] theorem ev_translationAction (p : P) (c : R.O) (y : N) :
    ev y (B.translationAction p c) = ev (B.tail (B.inc y * p)) c := rfl

theorem translationAction_inc (y : N) (c : R.O) :
    B.translationAction (B.inc y) c = R.regular.right y c :=
  ev_ext fun z => by
    simp
    rfl

theorem translationAction_compat : S.Compat R.levels B.translationAction :=
  fun _ _ _ => ev_ext fun y => by
    rw [R.ev_scale, ev_translationAction, ev_translationAction, R.ev_scale]
    unfold DilationGroup.ν
    rw [B.arrow.dilate, ← map_mul, B.tail_dilate]

theorem Map.translationAction {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
    (f : B.Map B') (p : P) (c : R'.O) :
    f.reductiveAction.dilationGroup.reg.pull (B'.translationAction (f.p p) c) =
      B.translationAction p (f.reductiveAction.dilationGroup.reg.pull c) :=
  ev_ext fun _ => by simp [f.tail,f.inc]

variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : RationalRep O V)

def cofreeAction : RationalRep S.O (R.O ⊗[ℂ] V) :=
  B.translationAction.tensor (ρ.along _ B.reg_base)

theorem cofreeAction_tmul (p : P) (c : R.O) (v : V) :
    B.cofreeAction ρ p (c ⊗ₜ[ℂ] v) = B.translationAction p c ⊗ₜ[ℂ] ρ (B.base p) v := rfl

theorem onN_cofreeAction :
    B.onN (B.cofreeAction ρ) = R.cofreeAct V := by
  refine RationalRep.ext fun y t => ?_
  induction t with
  | add => simp only [map_add, *]
  | tmul =>
    simp [cofreeAction_tmul,translationAction_inc,DilationGroup.cofreeAct]
    rfl

theorem cofreeAction_readAt : (B.onG (B.cofreeAction ρ)).Intertwines ρ (evalTensor 1) := by
  intro g t
  induction t with
  | add => simp only [map_add, *]
  | tmul => simp [cofreeAction_tmul]

theorem cofreeAction_compat {D : Complex ℂ V} (h : EquivariantComplex D ρ) :
    S.Compat (tensorL R.levels D.toGrading) (B.cofreeAction ρ) :=
  B.translationAction_compat.tensor (by
    intro z p v
    change scale _ z (ρ (B.base (S.dilate _ p)) v) = ρ (B.base p) _
    rw [base_dilate, (h _).grade.scale])

theorem cofreeAction_compatibleAction {D : Complex ℂ V} (h : EquivariantComplex D ρ)
    {X : Complex ℂ (R.O ⊗[ℂ] V)}
    (e : X.toGrading = tensorL R.levels D.toGrading)
    (n : R.CompatibleAction X (R.cofreeAct V)) (g : EquivariantComplex X
        (B.onG (B.cofreeAction ρ))) :
    S.CompatibleAction X (B.cofreeAction ρ) where
  compat := by rw [e]; exact B.cofreeAction_compat ρ h
  d := by
    rw [← B.onN_cofreeAction] at n
    intro p v
    induction p using B.cases with
    | h z y =>
      rw [RationalRep.mul, RationalRep.mul]
      exact ((g z).d _).symm.trans
        (congrArg (B.cofreeAction ρ (B.con z)) (n.d y v))

theorem Maps_con (α : RationalRep S.O V) (g : G) :
    ((B.onN α).along _ ((B.reductiveAction.arrow g⁻¹).reg)).Intertwines
      (B.onN α) (B.onG α g) := by
  intro y v
  change α _ (α (B.inc (B.reductiveAction.ad g⁻¹ y)) v) = α (B.inc y) (α _ v)
  simp [← RationalRep.mul, B.inc_reductiveAction_ad, mul_assoc]

end SemidirectProduct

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

abbrev DilationHom.twice (f : DilationHom R R') : DilationHom (R.prod R) (R'.prod R') :=
  ⟨MonoidHom.prodMap f.groupHom f.groupHom, f.arrow.prodMap f.arrow⟩

def ProductDiagram.twice {Q : Type} [Group Q] {T : DilationGroup Q} (C : ProductDiagram R R' T) :
    ProductDiagram (R.prod R) (R'.prod R') (T.prod T) where
  fst := C.fst.twice
  snd := C.snd.twice
  l := C.l.twice
  r := C.r.twice
  commute _ _ := Prod.ext (C.commute ..) (C.commute ..)
  fst_l _ := Prod.ext (C.fst_l _) (C.fst_l _)
  fst_r _ := Prod.ext (C.fst_r _) (C.fst_r _)
  snd_l _ := Prod.ext (C.snd_l _) (C.snd_l _)
  snd_r _ := Prod.ext (C.snd_r _) (C.snd_r _)
  both _ := Prod.ext (C.both _) (C.both _)

namespace SlotSystem
variable (L : SlotSystem J) (R)

abbrev activePull {f : x ⟶ y} (hf : Active f) :
    DilationHom (L.dilationGroup R y) (L.dilationGroup R x) :=
  ⟨L.pullHom hf, .pi fun i => .eval _ (L.targetSlot hf i)⟩

theorem activePull_eq {f : x ⟶ y} (hf : Active f) :
    L.activePull R hf = L.transition R (.none J) f :=
  DilationHom.ext fun u => by
    rw [L.transition_active _ _ hf]
    exact funext fun i => (R.dilate_one (L.pull hf u i)).symm

abbrev transition2 {f : x ⟶ y} (hf : Active f) :
    DilationHom (L.dilationGroup2 R y) (L.dilationGroup2 R x) :=
  (L.activePull R hf).twice

abbrev restrictSlots2 {p : x ⟶ a} (hp : Projects p) :
    DilationHom (L.dilationGroup2 R x) (L.dilationGroup2 R a) :=
  (L.restrictSlots R hp).twice

abbrev productDiagram2 {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    ProductDiagram (L.dilationGroup2 R x) (L.dilationGroup2 R a) (L.dilationGroup2 R b) :=
  (L.productDiagram R (.none J) c).twice

theorem transition2_id (x : J) : L.transition2 R (.id x) = .id _ :=
  DilationHom.ext fun n => Prod.ext
    (funext fun i => congrArg n.1 (L.targetSlot_id i))
    (funext fun i => congrArg n.2 (L.targetSlot_id i))

theorem restrictSlots2_id (x : J) : L.restrictSlots2 R (Projects.id_mem x) = .id _ :=
  DilationHom.ext fun n => Prod.ext
    (funext fun i => congrArg n.1 (L.sourceSlot_id i))
    (funext fun i => congrArg n.2 (L.sourceSlot_id i))

theorem transition2_comp {f : x ⟶ y} {g : y ⟶ z} (hf : Active f) (hg : Active g) :
    L.transition2 R (hf.comp hg) = (L.transition2 R hf).comp (L.transition2 R hg) :=
  DilationHom.ext fun n => Prod.ext
    (funext fun i => congrArg n.1 (L.targetSlot_comp hf hg i))
    (funext fun i => congrArg n.2 (L.targetSlot_comp hf hg i))

theorem restrictSlots2_comp {f : x ⟶ y} {g : y ⟶ z} (hf : Projects f) (hg : Projects g) :
    L.restrictSlots2 R (Projects.comp_mem f g hf hg) = (L.restrictSlots2 R hg).comp
      (L.restrictSlots2 R hf) :=
  DilationHom.ext fun n => Prod.ext
    (funext fun i => congrArg n.1 (L.sourceSlot_comp hf hg i))
    (funext fun i => congrArg n.2 (L.sourceSlot_comp hf hg i))

theorem transition2_square {f : x ⟶ y} {p : x ⟶ a} {q : y ⟶ b} {g : a ⟶ b}
    (hf : Active f) (hg : Active g) (hp : Projects p) (hq : Projects q)
    (e : f ≫ q = p ≫ g) :
    (L.restrictSlots2 R hp).comp (L.transition2 R hf) =
      (L.transition2 R hg).comp (L.restrictSlots2 R hq) :=
  DilationHom.ext fun n => Prod.ext
    (funext fun i => congrArg n.1 (L.square hf hg hp hq e i))
    (funext fun i => congrArg n.2 (L.square hf hg hp hq e i))

variable {R} (B : SemidirectProduct S R O)

abbrev splitSystemMap2 {f : x ⟶ y} (hf : Active f) :
    (L.split2 B y).Map (L.split2 B x) where
  p := L.pull2 hf
  n := L.pull2 hf
  g := L.pull2 hf
  arrow := (L.transition2 S hf).arrow
  inc _ := rfl
  con _ := rfl

abbrev restrictSplit2 {p : x ⟶ a} (hp : Projects p) :
    (L.split2 B x).Map (L.split2 B a) where
  p := (L.restrictSlots2 S hp).groupHom
  n := (L.restrictSlots2 R hp).groupHom
  g := { toFun := L.part2 hp, map_one' := rfl, map_mul' := fun _ _ => rfl }
  arrow := (L.restrictSlots2 S hp).arrow
  inc _ := rfl
  con _ := rfl

end SlotSystem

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

open scoped TensorProduct
open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

set_option backward.isDefEq.respectTransparency false

theorem DilationHom.dCoord (p : DilationHom R R') :
    IsDGMap R'.coordDG R.coordDG p.pull where
  graded := p.arrow.pull
  d _ := map_zero _

theorem DilationGroup.blank_coord (R : DilationGroup N) [Subsingleton N] :
    Function.Bijective (algebraMap ℂ R.O) := by
  constructor
  · intro a b e
    simpa using congrArg (ev 1) e
  · intro c
    refine ⟨ev 1 c, ev_ext fun n => ?_⟩
    rw [Subsingleton.elim n 1]
    simp

theorem DilationHom.pull_id (f : R.O) : (DilationHom.id R).pull f = f := rfl

namespace SlotSystem
variable (L : SlotSystem J) (R)

def coordCommutativeCoefficients2 : CommutativeCoefficients J where
  A x := (L.dilationGroup2 R x).O
  dg x := (L.dilationGroup2 R x).coordDG
  super x := (L.dilationGroup2 R x).super
  map hf := (L.transition2 R hf).pull
  inj hp := (L.restrictSlots2 R hp).pull
  dmap hf := (L.transition2 R hf).dCoord
  dinj hp := (L.restrictSlots2 R hp).dCoord
  map_id _ := by rw [transition2_id,DilationHom.pull_id]
  map_comp _ _ _ := by rw [transition2_comp,DilationHom.pull_comp]
  inj_id _ := by rw [restrictSlots2_id,DilationHom.pull_id]
  inj_comp _ _ _ := by rw [restrictSlots2_comp,DilationHom.pull_comp]
  square hf hg hp hq e v := by rw [← DilationHom.pull_comp,L.transition2_square R hf hg hp hq e,DilationHom.pull_comp]
  cuts c := (L.productDiagram2 R c).combineCoordinates_bijective
  scalar_of_empty h := by
    have := L.empty_of_empty h
    exact DilationGroup.blank_coord _

abbrev regularDiagram2 : SplitDiagram J Cochain :=
  (L.coordCommutativeCoefficients2 R).tensorCoefficients.chainDiagram

theorem regularDiagram2_unit (he : IsEmpty (Slot x)) (u : (L.dilationGroup2 R x).O) :
    chainMap ((L.regularDiagram2 R).unit he).hom u = ev 1 u := by
  change (L.coordCommutativeCoefficients2 R).emptyEquiv he u = ev 1 u
  have := L.empty_of_empty he
  obtain ⟨z, rfl⟩ := (DilationGroup.blank_coord (L.dilationGroup2 R x)).2 u
  exact ((L.coordCommutativeCoefficients2 R).emptyEquiv he).commutes z |>.trans
    ((ev _).commutes z).symm

variable {p : x ⟶ a} {q : x ⟶ b}

abbrev productEquiv2 (c : Cuts p q) := (L.productDiagram2 R c).combineCoordinates

theorem regularDiagram2_split (c : Cuts p q) (u : (L.dilationGroup2 R a).O)
    (v : (L.dilationGroup2 R b).O) :
    chainMap ((L.regularDiagram2 R).split c) (L.productEquiv2 R c (u ⊗ₜ[ℂ] v)) = u ⊗ₜ[ℂ] v := by
  have := (L.coordCommutativeCoefficients2 R).split_mul c u v
  rw [productEquiv2, ProductDiagram.combineCoordinates_tmul]
  exact this

variable (K : ChargedSystem J)

abbrev restriction (x : J) (d : Bool) :=
  TensorProduct ℂ (L.dilationGroup2 R x).O (K.obj x d)

def restrictionMap {f : x ⟶ y} (hf : Active f) (d : Bool) :
    L.restriction R K x d →ₗ[ℂ] L.restriction R K y d :=
  chainMap ((ChargedSystem.tensorWithDiagram (L.regularDiagram2 R) K).map hf d)

theorem restrictionMap_on {f : x ⟶ y} (hf : Active f) (d : Bool) (u t) :
    L.restrictionMap R K hf d (u ⊗ₜ[ℂ] t) = (L.transition2 R hf).pull u ⊗ₜ[ℂ] chainMap
      (K.map hf d) t :=
  rfl

theorem restrictionMap_comparisonMap {f : x ⟶ y} (hf : Active f) (d : Bool) (z) :
    evalTensor 1 (L.restrictionMap R K hf d z) = chainMap (K.map hf d) (evalTensor 1 z) := by
  unfold restriction at z
  induction z with
  | add => simp only [map_add, *]
  | tmul => rw [restrictionMap_on,evalTensor_tmul,evalTensor_tmul,map_smul,DilationHom.pull,ev_pull,map_one]

def restrictionUnit (he : IsEmpty (Slot x)) : L.restriction R K x false →ₗ[ℂ] ℂ :=
  chainMap ((ChargedSystem.tensorWithDiagram (L.regularDiagram2 R) K).unit he)

theorem restrictionUnit_comparisonMap (he : IsEmpty (Slot x)) (z) :
    L.restrictionUnit R K he z = chainMap (K.unit he) (evalTensor 1 z) := by
  unfold restriction at z
  induction z with
  | add => simp only [map_add, *]
  | tmul u t =>
    have := ChargedSystem.tensorWithDiagram_unit_tmul (L.regularDiagram2 R) K he u t
    rw [regularDiagram2_unit] at this
    rw [evalTensor_tmul, map_smul]
    exact this

def restrictionSplit (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    L.restriction R K x i →ₗ[ℂ] L.restriction R K a j ⊗[ℂ] L.restriction R K b k :=
  chainMap ((ChargedSystem.tensorWithDiagram (L.regularDiagram2 R) K).split c w)

private theorem gradedInterchange_even {T U V : Type}
    [AddCommGroup T] [AddCommGroup U] [AddCommGroup V]
    [Module ℂ T] [Module ℂ U] [Module ℂ V]
    (M : Grading ℂ U)
    (u : T) (v : R.O) (z : U ⊗[ℂ] V) :
    gradedInterchange R.levels M ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z) =
      TensorProduct.map (TensorProduct.mk _ _ _ u) (TensorProduct.mk _ _ _ v) z := by
  induction z with
  | add => simp [TensorProduct.tmul_add, *]
  | tmul =>
    rw [TensorProduct.map_tmul, gradedInterchange, TensorProduct.lift.tmul]
    induction v using R.within.induction with
    | zero => simp
    | add => simp [TensorProduct.tmul_add, *]
    | term i hi v hv =>
      obtain ⟨_, rfl⟩ := hi
      rw [tensor_left _ _ hv, signElement_loop, RationalRep.one]

theorem restrictionSplit_on (c : Cuts p q) {i j k} (w : ChargeSplit i j k)
    (u : (L.dilationGroup2 R a).O) (v : (L.dilationGroup2 R b).O) (t : K.obj x i) :
    L.restrictionSplit R K c w ((L.productEquiv2 R c (u ⊗ₜ[ℂ] v)) ⊗ₜ[ℂ] t) =
      TensorProduct.map (TensorProduct.mk _ _ _ u) (TensorProduct.mk _ _ _ v)
        (chainMap (K.split c w) t) := by
  have h := ChargedSystem.tensorWithDiagram_split_tmul (L.regularDiagram2 R) K c w
    (L.productEquiv2 R c (u ⊗ₜ[ℂ] v)) t
  rw [regularDiagram2_split] at h
  exact h.trans (gradedInterchange_even (L.dilationGroup2 R b) _ u v _)

@[elab_as_elim] theorem restriction_ind (c : Cuts p q) {i} (t : L.restriction R K x i)
    {F : L.restriction R K x i → Prop} (_zero : F 0) (add : ∀ x y, F x → F y → F (x+y))
    (tmul : ∀ u v t, F ((L.productEquiv2 R c (u ⊗ₜ[ℂ] v)) ⊗ₜ[ℂ] t)) : F t := by
  unfold restriction at t
  induction t with
  | add => exact add _ _ (by assumption) (by assumption)
  | tmul d t =>
    obtain ⟨d, rfl⟩ := (L.productDiagram2 R c).combineCoordinates_bijective.2 d
    induction d with
    | add => rw [map_add,TensorProduct.add_tmul]; apply add <;> assumption
    | tmul => apply tmul

theorem productEquiv_ev_one (c : Cuts p q)
    (u : (L.dilationGroup2 R a).O) (v : (L.dilationGroup2 R b).O) :
    ev 1 (L.productEquiv2 R c (u ⊗ₜ[ℂ] v)) = ev 1 u * ev 1 v := by
  rw [productEquiv2, ProductDiagram.combineCoordinates_tmul, map_mul, DilationHom.pull,
      DilationHom.pull, ev_pull, ev_pull, map_one, map_one]

theorem restrictionSplit_comparisonMap (c : Cuts p q) {i j k} (w : ChargeSplit i j k) (z) :
    TensorProduct.map (evalTensor 1) (evalTensor 1) (L.restrictionSplit R K c w z) =
      chainMap (K.split c w) (evalTensor 1 z) := by
  induction z using L.restriction_ind R K c with
  | _zero => simp
  | add => simp only [map_add, *]
  | tmul u v t =>
    rw [restrictionSplit_on, evalTensor_tmul, map_smul, productEquiv_ev_one]
    let z : TensorProduct ℂ (K.obj a j) (K.obj b k) := chainMap (K.split c w) t
    change TensorProduct.map _ _ (TensorProduct.map _ _ z) = _ • z
    induction z with
    | add => simp only [map_add,smul_add, *]
    | tmul =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
      simp [← TensorProduct.smul_tmul', smul_smul, mul_comm]

variable {R} (B : SemidirectProduct S R O)

private theorem productEquiv_translationAction (c : Cuts p q)
    (u : (L.dilationGroup2 R a).O) (v : (L.dilationGroup2 R b).O) (g) :
    (L.split2 B x).translationAction g (L.productEquiv2 R c (u ⊗ₜ[ℂ] v)) =
      L.productEquiv2 R c ((L.split2 B a).translationAction (L.part2 c.fst g) u ⊗ₜ[ℂ]
        (L.split2 B b).translationAction (L.part2 c.snd g) v) := by
  have m : ∀ u v, (L.split2 B x).translationAction g (u*v) =
      (L.split2 B x).translationAction g u * (L.split2 B x).translationAction g v :=
    fun _ _ => ev_ext fun _ => by simp
  rw [productEquiv2, ProductDiagram.combineCoordinates_tmul, ProductDiagram.combineCoordinates_tmul,
      m]
  exact congrArg₂ _ ((L.restrictSplit2 B c.fst).translationAction g u).symm
    ((L.restrictSplit2 B c.snd).translationAction g v).symm

variable (K : ChargedSystem.Doubled L O)

abbrev chargedSystemAct (x : J) (d : Bool) :
    RationalRep (doubles S.O (L.slotsAt x)) (L.restriction R K.toChargedSystem x d) :=
  (L.split2 B x).cofreeAction (K.act x d)

theorem restrictionMap_act {f : x ⟶ y} (hf : Active f) (d : Bool) :
    IntertwinesAlong (L.pull2 hf) (L.chargedSystemAct B K x d) (L.chargedSystemAct B K y d)
      (L.restrictionMap R K.toChargedSystem hf d) := by
  intro g z
  unfold restriction at z
  induction z with
  | add => simp only [map_add, *]
  | tmul u t =>
    rw [chargedSystemAct, SemidirectProduct.cofreeAction_tmul, restrictionMap_on, restrictionMap_on,
        chargedSystemAct, SemidirectProduct.cofreeAction_tmul]
    exact congrArg₂ (fun x y => x ⊗ₜ[ℂ] y) ((L.splitSystemMap2 B hf).translationAction g u)
      (K.act_map hf d ((L.split2 B y).base g) t)

theorem restrictionSplit_act (c : Cuts p q) {i j k} (w : ChargeSplit i j k) (g) (z) :
    L.restrictionSplit R K.toChargedSystem c w (L.chargedSystemAct B K x i g z) =
      TensorProduct.map (L.chargedSystemAct B K a j (L.part2 c.fst g))
        (L.chargedSystemAct B K b k (L.part2 c.snd g)) (L.restrictionSplit R K.toChargedSystem c w
            z) := by
  induction z using L.restriction_ind R K.toChargedSystem c with
  | _zero => simp
  | add => simp only [map_add, *]
  | tmul u v t =>
    rw [chargedSystemAct, SemidirectProduct.cofreeAction_tmul, productEquiv_translationAction,
        restrictionSplit_on, restrictionSplit_on, K.act_split]
    generalize chainMap (K.split c w) t = z
    change TensorProduct ℂ (K.obj a j) (K.obj b k) at z
    induction z with
    | add => simp only [map_add, *]
    | tmul => rfl

end SlotSystem

end

end OAI.RepresentationTheory.Graded
