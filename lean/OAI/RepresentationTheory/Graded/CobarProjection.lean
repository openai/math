import OAI.RepresentationTheory.Graded.MatrixDiagram
import OAI.RepresentationTheory.Graded.Shapiro
import OAI.RepresentationTheory.Graded.SlotActions

/-!
Coefficient systems of differential forms and the equivariant projection to the cobar model.
-/

/-! `TensorCoefficients` of form algebras. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open GradedTensor

section River

variable {N M K H : Type} [Group N] [Group M] [Group K] [Group H]
    {R : DilationGroup N} {S : DilationGroup M} {T : DilationGroup K} {U : DilationGroup H}
    {p q : Prop}

theorem DilationGroup.blank_form [Subsingleton N] (R : DilationGroup N) (p : Prop) :
    Function.Bijective (algebraMap ℂ (R.Form p)) := by
  have h : (Algebra.ofId ℂ (R.Form p)).comp (R.aug p) = .id .. := by
    apply (R.tau_gen p).ext
    intro f
    rw [AlgHom.comp_apply, DilationGroup.aug_tau, map_zero, AlgHom.id_apply]
    exact (DilationHom.tau_const p (.id R) (fun x => Subsingleton.elim ..) f).symm
  exact ⟨fun x y e => (show algebraMap ℂ ℂ x = algebraMap ℂ ℂ y from
    by rw [← (R.aug p).commutes,← (R.aug p).commutes,e]),
    fun v => ⟨_, DFunLike.congr_fun h v⟩⟩

namespace DilationHom

abbrev pullForms (a : DilationHom R S) (h : q → p) :
    S.Form q →ₐ[ℂ] R.Form p := a.arrow.formMap h

theorem pullForms_isDGMap (a : DilationHom R S) (h : q → p) :
    IsDGMap (S.form q) (R.form p) (a.pullForms h) := a.arrow.dmap _

theorem pullForms_tau (a : DilationHom R S) (h : q → p) (f : S.O) :
    a.pullForms h (S.tau q f) = R.tau p (a.pull f) := a.arrow.formMap_tau _ _

theorem pull_comp (a : DilationHom S T) (b : DilationHom R S) (f : T.O) :
    (a.comp b).pull f = b.pull (a.pull f) := rfl

theorem squared {a : DilationHom R S} {b : DilationHom S U} {c : DilationHom R T}
    {d : DilationHom T U}
    (h : b.comp a = d.comp c) (p : Prop) (v : U.Form p) :
    a.forms p (b.forms p v) = c.forms p (d.forms p v) := by
  rw [← forms_comp, ← forms_comp, h]

theorem squared_pullForms {a : DilationHom R S} {b : DilationHom S U} {c : DilationHom R T}
    {d : DilationHom T U}
    (h : b.comp a = d.comp c) (hs : q → p) (v : U.Form q) :
    a.pullForms hs (b.forms q v) = c.forms p (d.pullForms hs v) := by
  suffices (a.pullForms hs).comp (b.forms q) = (c.forms p).comp (d.pullForms hs) from
    DFunLike.congr_fun this v
  apply (U.tau_gen q).ext
  intro f
  rw [AlgHom.comp_apply, AlgHom.comp_apply, tau, pullForms_tau, pullForms_tau, tau,
      ← pull_comp, ← pull_comp, h]

end DilationHom

theorem CommutingMaps.natural {M' K' : Type} [Group M'] [Group K']
    {S' : DilationGroup M'} {T' : DilationGroup K'}
    (A : CommutingMaps R S T) (B : CommutingMaps U S' T')
    (a : DilationHom U R) (b : DilationHom S' S) (c : DilationHom T' T)
    (hb : a.comp B.l = A.l.comp b) (hc : a.comp B.r = A.r.comp c)
    (hs : q → p) (v : R.Form q) :
    B.split p (a.pullForms hs v) =
      (b.pullForms_isDGMap hs).tensorMap (c.pullForms_isDGMap hs) (A.split q v) := by
  suffices (B.split p).comp (a.pullForms hs) =
      ((b.pullForms_isDGMap hs).tensorMap (c.pullForms_isDGMap hs)).comp (A.split q)
    from DFunLike.congr_fun this v
  apply (R.tau_gen q).ext
  intro f
  rw [AlgHom.comp_apply, AlgHom.comp_apply, DilationHom.pullForms_tau, B.split_tau, A.split_tau,
      map_add, IsDGMap.tensorMap, bimap_left, bimap_right, DilationHom.pullForms_tau, DilationHom.pullForms_tau]
  simp only [← DilationHom.pull_comp, hb, hc]

end River

namespace GradedTensor
variable {A B C : Type}
    [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
    {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C}
    (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (F : DGAlgebra ℂ C)

theorem rotateD_ll (a : A) :
    rotateD D E F (left _ _ (left (underlyingGrading D) (underlyingGrading E) a)) = left _ _ a :=
  rotate_left_left (R := underlyingGrading D) (S := underlyingGrading E)
    (T := underlyingGrading F) a

theorem rotateD_lr (b : B) :
    rotateD D E F (left _ _ (right (underlyingGrading D) (underlyingGrading E) b)) =
      right _ _ (left (underlyingGrading E) (underlyingGrading F) b) :=
  rotate_left_right (R := underlyingGrading D) (S := underlyingGrading E)
    (T := underlyingGrading F) b

theorem rotateD_r (c : C) :
    rotateD D E F (right _ _ c) = right _ _ (right (underlyingGrading E) (underlyingGrading F) c) :=
  rotate_right (R := underlyingGrading D) (S := underlyingGrading E) (T := underlyingGrading F) c

end GradedTensor

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

namespace SlotSystem
variable (L : SlotSystem J) (R : DilationGroup N) (T : DilationCharacter J) (P₀ : Prop)

abbrev formsAt (x : J) := (L.dilationGroup R x).form P₀

variable {p : x ⟶ a} {q : x ⟶ b}

abbrev decomposeForms (c : Cuts p q) := (L.productDiagram R T c).split P₀

theorem dparting (c : Cuts p q) :
    IsDGMap (L.formsAt R P₀ x) (dg (L.formsAt R P₀ a) (L.formsAt R P₀ b))
      (L.decomposeForms R T P₀ c) :=
  (L.productDiagram R T c).dsplit P₀

theorem decomposeForms_tau (c : Cuts p q) (u : (L.dilationGroup R x).O) :
    L.decomposeForms R T P₀ c ((L.dilationGroup R x).tau P₀ u) =
      left _ _ ((L.dilationGroup R a).tau P₀ ((L.transition R T p).pull u)) +
      right _ _ ((L.dilationGroup R b).tau P₀ ((L.transition R T q).pull u)) :=
  (L.productDiagram R T c).split_tau P₀ u

private theorem flip (c : Cuts p q) :
    L.decomposeForms R T P₀ c.flip =
      (exchange _ _).comp (L.decomposeForms R T P₀ c) := by
  apply ((L.dilationGroup R x).tau_gen P₀).ext
  intro u
  rw [decomposeForms_tau, AlgHom.comp_apply, decomposeForms_tau, map_add, exchange_left,
      exchange_right, add_comm]

private theorem cons (c : Cuts p (𝟙 x)) :
    L.decomposeForms R T P₀ c = right _ _ := by
  apply ((L.dilationGroup R x).tau_gen P₀).ext
  intro u
  have h (n) : (L.transition R T p).groupHom n = 1 := by
    funext i
    simpa only [sourceSlot_id, Pi.one_apply] using L.transition_other R T c n i
  rw [decomposeForms_tau, DilationHom.tau_const P₀ _ h, map_zero, zero_add, L.transition_id]; rfl

private theorem coassoc {x a b c ab bc : J} {i : x ⟶ ab} {j : x ⟶ bc}
    {p : ab ⟶ a} {q : ab ⟶ b} {r : bc ⟶ b} {s : bc ⟶ c}
    {l : x ⟶ a} {h : x ⟶ c} (d : Cuts p q) (e : Cuts r s)
    (f : Cuts i h) (g : Cuts l j) (e₁ : i ≫ p = l)
    (e₂ : i ≫ q = j ≫ r) (e₃ : j ≫ s = h) :
    (rotateD (L.formsAt R P₀ a) (L.formsAt R P₀ b) (L.formsAt R P₀ c)).comp
      (((L.dparting R T P₀ d).tensorMap (.id (L.formsAt R P₀ c))).comp
          (L.decomposeForms R T P₀ f)) =
    ((IsDGMap.id (L.formsAt R P₀ a)).tensorMap (L.dparting R T P₀ e)).comp
      (L.decomposeForms R T P₀ g) := by
  apply ((L.dilationGroup R x).tau_gen P₀).ext
  intro u
  simp only [AlgHom.comp_apply, decomposeForms_tau, IsDGMap.tensorMap, map_add, bimap_left,
      bimap_right,
    AlgHom.id_apply, rotateD_ll, rotateD_lr, rotateD_r,
    ← DilationHom.pull_comp, ← L.transition_comp, e₁, e₂, e₃, add_assoc]

abbrev formsCoefficientSystem : CoefficientSystem J where
  A x := (L.dilationGroup R x).Form P₀
  dg := L.formsAt R P₀
  map {_ _ f} _ := (L.transition R T f).forms P₀
  dmap {_ _ f} _ := (L.transition R T f).dforms P₀
  map_id _ := by rw [L.transition_id,DilationHom.forms_id]
  map_comp _ _ _ := by rw [L.transition_comp,DilationHom.forms_comp]
  scalar_of_empty {x} hx := by
    have := L.empty_of_empty hx
    exact (L.dilationGroup R x).blank_form P₀

def forms : TensorCoefficients J where
  toCoefficientSystem := L.formsCoefficientSystem R T P₀
  split := L.decomposeForms R T P₀
  dsplit := L.dparting R T P₀
  natural := by
    intro _ _ _ _ _ _ f l r p q p' q' cx cy hf hl hr el er v
    refine (L.productDiagram R T cx).natural (L.productDiagram R T cy).toCommutingMaps
      (L.transition R T f) (L.transition R T l) (L.transition R T r) ?_ ?_ (fun x : P₀ => x) v
    · simpa only [L.transition_comp] using! congrArg (L.transition R T) el
    · simpa only [L.transition_comp] using! congrArg (L.transition R T) er
  flip c v := DFunLike.congr_fun (L.flip R T P₀ c) v
  cons c eq v := by subst eq; exact DFunLike.congr_fun (L.cons R T P₀ c) v
  coassoc d e f g e₁ e₂ e₃ v := DFunLike.congr_fun (L.coassoc R T P₀ d e f g e₁ e₂ e₃) v

end SlotSystem

theorem ReductiveAction.outer_forms (K : ReductiveAction R O) (K' : ReductiveAction R' O')
    (p : Prop) (g : G) (g' : G') (v : GradedTensor (R.formAlgebraGrading p)
        (R'.formAlgebraGrading p)) :
    outer _ _ (K.forms p) (K'.forms p) (g, g') v =
      ((K.inverseAction g).dforms p).tensorMap ((K'.inverseAction g').dforms p) v := by
  induction v using GradedTensor.induction with
  | zero => simp
  | add => simp [*]
  | tmul => rw [outer_tmul,IsDGMap.tensorMap,bimap_tmul]; rfl

namespace SlotSystem
variable (L : SlotSystem J) (K : ReductiveAction R O) (T : DilationCharacter J) (P₀ : Prop)

abbrev formsBaseAction : (L.formsCoefficientSystem R T P₀).Action L O where
  act x := (L.reductiveAction K x).forms P₀
  equivariantDGA x := (L.reductiveAction K x).equivariantDGA P₀
  act_map hf g v := DilationHom.squared (L.transition_act K T hf g).symm P₀ v

def formsAction : (L.forms R T P₀).Action L O where
  toAction := L.formsBaseAction K T P₀
  act_split {x a b} _ _ c g v := by
    refine ((L.productDiagram R T c).natural (L.productDiagram R T c).toCommutingMaps
      ((L.reductiveAction K x).inverseAction g)
      ((L.reductiveAction K a).inverseAction (L.part c.fst g))
      ((L.reductiveAction K b).inverseAction (L.part c.snd g))
      (L.transition_part K T c.fst g) (L.transition_part K T c.snd g)
      (fun z : P₀ => z) v).trans ?_
    exact ((L.reductiveAction K a).outer_forms (L.reductiveAction K b) P₀ _ _
      (L.decomposeForms R T P₀ c v)).symm

def formsCommutativeCoefficients (L : SlotSystem J) (R : DilationGroup N)
    (T : DilationCharacter J) :
    CommutativeCoefficients J where
  toCoefficientSystem := L.formsCoefficientSystem R T True
  super x := (L.dilationGroup R x).g_super True trivial
  inj hp := (L.restrictSlots R hp).forms True
  dinj hp := (L.restrictSlots R hp).dforms True
  inj_id _ := by rw [L.restrictSlots_id,DilationHom.forms_id]
  inj_comp _ _ _ := by rw [L.restrictSlots_comp,DilationHom.forms_comp]
  square hf hg hp hq e := DilationHom.squared (L.transition_square R T hf hg hp hq e) True
  cuts c := (L.productDiagram R T c).externalTensor.bijective

def formsCommutativeCoefficientsAction : (L.formsCommutativeCoefficients R T).Action L O where
  toAction := L.formsBaseAction K T True
  act_inj hp g := DilationHom.squared (L.restrictSlots_part K hp g).symm True

variable (R)

theorem forms_split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (L.formsCommutativeCoefficients R T).split c = L.decomposeForms R T True c :=
  AlgHom.ext fun v =>
    ((L.formsCommutativeCoefficients R T).merge_bijective c).1
      ((((L.formsCommutativeCoefficients R T).splitIso c).symm_apply_apply v).trans
        (DFunLike.congr_fun (L.productDiagram R T c).merge_split v).symm)

end SlotSystem

end

end OAI.RepresentationTheory.Graded

/-! Maps between systems of forms. -/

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

structure SystemMap (L : SlotSystem J) (R : DilationGroup N) (T : DilationCharacter J)
    (M : SlotSystem J) (R' : DilationGroup N') (T' : DilationCharacter J) where
  via (x : J) : DilationHom (M.dilationGroup R' x) (L.dilationGroup R x)
  transition {x y : J} (f : x ⟶ y) :
    (L.transition R T f).comp (via y) =
      (via x).comp (M.transition R' T' f)
  restrictSlots {x y : J} {f : x ⟶ y} (h : Projects f) :
    (L.restrictSlots R h).comp (via x) =
      (via y).comp (M.restrictSlots R' h)

variable {L M : SlotSystem J} {T T' : DilationCharacter J}

namespace SystemMap

variable (A : SystemMap L R T M R' T') {p q : Prop}

def coefficientSystem (hs : p → q) :
    (L.formsCoefficientSystem R T p).Hom (M.formsCoefficientSystem R' T' q) where
  app x := (A.via x).pullForms hs
  dmap x := (A.via x).pullForms_isDGMap hs
  natural _ := DilationHom.squared_pullForms (A.transition _) hs

def tensorCoefficients (hs : p → q) :
    (L.forms R T p).Hom (M.forms R' T' q) where
  toHom := A.coefficientSystem hs
  split {x a b} _ _ c := (L.productDiagram R T c).natural
    (M.productDiagram R' T' c).toCommutingMaps (A.via x) (A.via a) (A.via b)
    (A.transition _).symm (A.transition _).symm hs

def commutativeCoefficients :
    (L.formsCommutativeCoefficients R T).Hom (M.formsCommutativeCoefficients R' T') where
  toHom := A.coefficientSystem _root_.id
  inj hp := DilationHom.squared_pullForms (A.restrictSlots hp) _root_.id

variable {O' : CoordinateRing G}

def Compatible (K : ReductiveAction R O) (K' : ReductiveAction R' O') (u : L.Hom M) : Prop :=
  ∀ x (g : M.slotsAt x → G),
    ((L.reductiveAction K x).inverseAction (g ∘ u.app x)).comp (A.via x) =
      (A.via x).comp ((M.reductiveAction K' x).inverseAction g)

variable {A} {K : ReductiveAction R O} {K' : ReductiveAction R' O'} {u : L.Hom M}

theorem Compatible.coefficientSystem (h : A.Compatible K K' u) (hs : p → q) :
    (A.coefficientSystem hs).Equivariant u (L.formsBaseAction K T p) (M.formsBaseAction K' T' q) :=
  fun x g v => (DilationHom.squared_pullForms (h x g) hs v).symm

theorem Compatible.tensorCoefficients (h : A.Compatible K K' u) (hs : p → q) :
    (A.tensorCoefficients hs).Equivariant u (L.formsAction K T p) (M.formsAction K' T' q) :=
  h.coefficientSystem hs

theorem Compatible.commutativeCoefficients (h : A.Compatible K K' u) :
    A.commutativeCoefficients.Equivariant u (L.formsCommutativeCoefficientsAction K T)
      (M.formsCommutativeCoefficientsAction K' T') :=
  h.coefficientSystem (fun _ => trivial)

def id (L : SlotSystem J) (R : DilationGroup N) (T : DilationCharacter J) :
    SystemMap L R T L R T where
  via _ := .id _
  transition _ := rfl
  restrictSlots _ := rfl

theorem compatible_id (L : SlotSystem J) (K : ReductiveAction R O) (T : DilationCharacter J) :
    (id L R T).Compatible K K (SlotSystem.id L) :=
  fun _ _ => rfl

abbrev viaLoc (u : L.Hom M) (a : DilationHom R' R) (x : J) :
    DilationHom (M.dilationGroup R' x) (L.dilationGroup R x) :=
  ⟨_, DilationGroup.DilationMap.pi fun i => a.arrow.comp (.eval _ (u.app x i))⟩

theorem viaLoc_eval (u : L.Hom M) (a : DilationHom R' R) (n : M.slotsAt x → N') (i : L.slotsAt x) :
    (viaLoc u a x).groupHom n i = a.groupHom (n (u.app x i)) := rfl

def intertwinesAlong (T : DilationCharacter J) (u : L.Hom M) (a : DilationHom R' R) :
    SystemMap L R T M R' T where
  via := viaLoc u a
  transition {x y} f := by
    refine DilationHom.ext fun n => funext fun i => ?_
    change (L.transition R T f).groupHom ((viaLoc u a y).groupHom n) i =
      a.groupHom ((M.transition R' T f).groupHom n (u.app x i))
    have e := u.natural f i
    cases h : L.loc f i with
    | none =>
      rw [h] at e
      rw [L.transition_none R T h, M.transition_none R' T e, map_one]
    | some j =>
      rw [h, Option.map_some] at e
      rw [L.transition_some R T h, M.transition_some R' T e, viaLoc_eval, a.arrow.dilate]
  restrictSlots {x y} _ hp := by
    refine DilationHom.ext fun n => funext fun i => ?_
    change a.groupHom (n (u.app x (L.sourceSlot hp i))) =
      a.groupHom (n (M.sourceSlot hp (u.app y i)))
    rw [u.projects]

theorem compatible_intertwinesAlong (T : DilationCharacter J) (u : L.Hom M) (a : DilationHom R' R)
    (ad : ∀ g n, a.groupHom (K'.ad g n) = K.ad g (a.groupHom n)) :
    (intertwinesAlong T u a).Compatible K K' u :=
  fun _ _ => DilationHom.ext fun _ => funext fun _ => (ad _ _).symm

end SystemMap

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open CurrentAlgebra

namespace DilationGroup
variable {N : Type} [Group N] (R : DilationGroup N)

theorem uncons :
    ∃ r : R.Form False →ₗ[ℂ] R.RegularForms False, r 1 = 0 ∧
      ∀ a f, r (a * R.tau False f) =
        flipSign (R.form False).toGrading a ⊗ₜ[ℂ] removeConstant R.O f := by
  let u : R.Form False →ₐ[ℂ] R.RegularForms False :=
    Algebra.TensorProduct.includeLeft.comp ((R.algebraGrading False).auto minus)
  let v : R.Form False →ₐ[ℂ] R.RegularForms False :=
    (Algebra.ofId _ _).comp (R.aug False)
  have h : R.Normalized False ((TensorProduct.mk ℂ (R.Form False) _ 1) ∘ₗ removeConstant R.O) :=
    ⟨by simp [removeConstant_def], False.elim⟩
  obtain ⟨g, hg⟩ := h.factor
  obtain ⟨r, hr, e⟩ := (R.freeFormAlgebra False).deriv u v g False.elim
  have one : r 1 = 0 := by simpa using (e 1 1).symm
  have rt (f) : r (R.tau False f) = 1 ⊗ₜ[ℂ] removeConstant R.O f :=
    (hr _).trans (hg f)
  refine ⟨r, one, fun a f => ?_⟩
  rw [e, rt, show v (R.tau False f) = 0 by simp [v], mul_zero, zero_add]
  change (flipSign (R.form False).toGrading a ⊗ₜ[ℂ] (1 : R.O)) * _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

def evaluateCoefficients : R.RegularForms False →ₗ[ℂ] R.Form False :=
  contractRight (ev 1).toLinearMap

theorem evaluateCoefficients_tmul (a : R.Form False) (f : R.O) :
    R.evaluateCoefficients (a ⊗ₜ[ℂ] f) = ev 1 f • a := rfl

def contractingHomotopy : R.RegularForms False →ₗ[ℂ] R.Form False :=
  R.evaluateCoefficients ∘ₗ (R.regularForms False).d - (R.form False).d ∘ₗ R.evaluateCoefficients

theorem contractingHomotopy_tmul (a : R.Form False) (f : R.O) :
    R.contractingHomotopy (a ⊗ₜ[ℂ] f) =
      flipSign (R.form False).toGrading a * R.tau False f := by
  obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
  conv_rhs => rhs; rw [← h.counit_r]
  rw [contractingHomotopy, LinearMap.sub_apply, LinearMap.comp_apply, regularForms,
    (R.twistingCochain_tau False).d_tmul R.translation.compatibleAction a (h.right_orbitExpansion R.regular)]
  simp [show R.coordDG.d f = 0 from rfl, evaluateCoefficients_tmul, Finset.mul_sum]

theorem evaluateCoefficients_ext {x : R.RegularForms False} (h : R.evaluateCoefficients x = 0)
    (hd : R.evaluateCoefficients ((R.regularForms False).d x) = 0) : x = 0 := by
  obtain ⟨r, _, e⟩ := R.uncons
  have recovers (t : R.RegularForms False) :
      r (R.contractingHomotopy t) + R.evaluateCoefficients t ⊗ₜ[ℂ] 1 = t := by
    induction t using TensorProduct.inductionOn with
    | add _ _ p q =>
      rw [map_add, map_add, map_add, TensorProduct.add_tmul, add_add_add_comm, p, q]
    | tmul => simp [contractingHomotopy_tmul,e,removeConstant_def,TensorProduct.tmul_sub,evaluateCoefficients_tmul,TensorProduct.smul_tmul]
  simpa [contractingHomotopy, h, hd] using (recovers x).symm

theorem evaluateCoefficients_d_cover (a : R.Form False) :
    ∃ c y, R.evaluateCoefficients (R.constantForms False c + (R.regularForms False).d y) = a := by
  induction a using (R.tau_gen False).word with
  | scalar c =>
    exact ⟨c,
        0, by simp [constantForms_apply, evaluateCoefficients_tmul, Algebra.algebraMap_eq_smul_one]⟩
  | add _ _ h j =>
    obtain ⟨c, y, rfl⟩ := h
    obtain ⟨d, z, rfl⟩ := j
    exact ⟨c+d, y+z, by simp only [map_add]; abel⟩
  | next a _ f =>
    let w := flipSign (R.form False).toGrading a
    refine ⟨0, w ⊗ₜ[ℂ] removeConstant R.O f, ?_⟩
    have := R.contractingHomotopy_tmul w (removeConstant R.O f)
    simpa [contractingHomotopy, w, removeConstant_def, evaluateCoefficients_tmul] using this

theorem cobar_quasiIso :
    QuasiIso scalarDG.toComplex (R.regularForms False) (R.constantForms False) := by
  apply quasiIso_constantForms
  intro _ x _ z
  obtain ⟨c, y, e⟩ := R.evaluateCoefficients_d_cover (R.evaluateCoefficients x)
  exact ⟨c, y, sub_eq_zero.mp (R.evaluateCoefficients_ext
    (by rw [map_sub, e, sub_self])
    (by rw [map_sub,z,sub_zero,map_add,(R.regularForms False).d_sq,
            ← (R.constantForms_chainCompatible False).d, scalarDG_d, map_zero, add_zero, map_zero]))⟩

end DilationGroup

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace DilationGroup
variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable {P : Type} [Group P] {S : DilationGroup P}
variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}
    {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}

abbrev twistedComplex (S : DilationGroup P) (p : Prop) {α : RationalRep S.O U}
    (h : S.CompatibleAction C α) :=
  (S.twistingCochain_tau p).cx h

theorem twistedComplex_shortExactComplex (p : Prop)
    (ha : S.CompatibleAction C α) (hb : S.CompatibleAction D ρ) (hc : S.CompatibleAction E σ)
    (h : ShortExactComplex C D E f g) (mf : α.Intertwines ρ f) (mg : ρ.Intertwines σ g) :
    ShortExactComplex (S.twistedComplex p ha) (S.twistedComplex p hb) (S.twistedComplex p hc)
      (f.lTensor _) (g.lTensor _) :=
  ⟨h.toShortExact.lTensor _,
    (S.twistingCochain_tau p).chainCompatible_coeff ha hb h.left mf,
    (S.twistingCochain_tau p).chainCompatible_coeff hb hc h.right mg⟩

theorem twistedComplex_chainCompatible (ha : S.CompatibleAction C α) :
    ChainCompatible (S.twistedComplex False ha) (S.twistedComplex True ha)
      (S.projection.toLinearMap.rTensor _) :=
  (S.twistingCochain_tau False).chainCompatible ha (S.twistingCochain_tau True) ha
    S.dmap_projection (ChainCompatible.id C) IsRegular.id (fun _ _ => rfl) S.projection_tau

private def ExactComparison (ha : S.CompatibleAction C α) (i : Degree) : Prop :=
  ConeExact (S.twistedComplex False ha) (S.twistedComplex True ha)
    (S.projection.toLinearMap.rTensor _) i

variable {i : Degree}

private theorem matched_drop
    (ha : S.CompatibleAction C α) (hb : S.CompatibleAction D ρ) (hc : S.CompatibleAction E σ)
    (h : ShortExactComplex C D E f g) (mf : α.Intertwines ρ f) (mg : ρ.Intertwines σ g)
    (mb : ExactComparison hb i) (mc : ExactComparison hc (i-step)) :
    ExactComparison ha i :=
  ConeExact.drop (twistedComplex_shortExactComplex False ha hb hc h mf mg)
    (twistedComplex_shortExactComplex True ha hb hc h mf mg)
    (twistedComplex_chainCompatible hb)
    (fun x => by induction x <;> simp [*]) (fun x => by induction x <;> simp [*])
    mb mc

private theorem matched_cofreeComplex (pos : S.Positive) (C : Complex ℂ U) (i : Degree) :
    ExactComparison (S.cofree_compatible C) i :=
  ((S.quasiIso_cofreeForms False S.cobar_quasiIso C).pre
    (twistedComplex_chainCompatible (S.cofree_compatible C))
    ((S.quasiIso_cofreeForms True (S.deRhamAlgebra_quasiIso pos) C).congr (fun u => by
      simp only [LinearMap.comp_apply]
      change _ = S.projection 1 ⊗ₜ[ℂ] _
      rw [map_one S.projection]; rfl))).coneExact i

attribute [local instance] SemidirectProduct.Map.cofree_add SemidirectProduct.Map.cofree_module

theorem twistedComplex_quasiIso (pos : S.Positive) {k : ℤ}
    (ha : S.CompatibleAction C α) (hk : BoundedBelow C k) :
    QuasiIso (S.twistedComplex False ha) (S.twistedComplex True ha)
      (S.projection.toLinearMap.rTensor _) := by
  apply QuasiIso.of_coneExact (twistedComplex_chainCompatible ha)
  intro i
  change ExactComparison ha i
  suffices ∀ n : ℕ, totalDegree i + 1 < k + n → ExactComparison ha i from
    this (totalDegree i + 2 - k).toNat (by omega)
  intro n
  induction n generalizing U i with
  | zero =>
    intro e
    exact (twistingCochain_boundedBelow pos False ha hk).coneExact
      (twistingCochain_boundedBelow pos True ha hk) (by simpa using e)
  | succ n ih =>
    intro e
    have l := ha.cofreeLift_chainCompatible (ChainCompatible.id C)
    have c := ShortExactComplex.quot l cofreeLift_id_injective
    have mf := S.cofreeLift_maps α LinearMap.id
    have mg := (S.cofreeAct U).maps_quot _ mf.range
    have hc := (S.cofree_compatible C).quot l.range mf.range
    exact matched_drop ha (S.cofree_compatible C) hc c mf mg (matched_cofreeComplex pos C i)
      (ih hc ((S.cofreeComplex_boundedBelow hk).image c.right.grade c.surj) (i-step) (by
        have := add_delta (i-step) step
        rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this
        omega))

theorem twistedComplex_scalarDG (S : DilationGroup P) (p : Prop) :
    QuasiIso (S.form p).toComplex (S.twistedComplex p
        (CompatibleAction.trivial S scalarDG.toComplex))
      ((TensorProduct.mk ℂ _ _).flip 1) := by
  refine QuasiIso.bij ⟨?_, ?_⟩ (TensorProduct.rid ℂ _).symm.bijective
  · intro i x hx
    rw [← add_zero i]
    exact degree_tmul hx (scalarDG_degree 1)
  · intro x
    have := (S.twistingCochain_tau p).d_tmul_inv (CompatibleAction.trivial S scalarDG.toComplex) x
      (v := 1) (fun _ => rfl)
    rw [scalarDG_d, TensorProduct.tmul_zero, add_zero] at this
    exact this.symm

theorem projection_quasiIso (pos : S.Positive) :
    QuasiIso (S.form False).toComplex (S.form True).toComplex S.projection.toLinearMap := by
  have floor : BoundedBelow scalarDG.toComplex 0 := by
    intro i x hx z
    obtain rfl : i = 0 := not_not.mp fun n => z (scalarDG_vanishes n hx)
    exact le_rfl
  exact (S.twistedComplex_scalarDG True).post S.dmap_projection.chainCompatible
    (((twistedComplex_quasiIso pos _ floor).comp (S.twistedComplex_scalarDG False)).congr (fun _ => rfl))

end DilationGroup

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

namespace SlotSystem

variable (L : SlotSystem J) (K : ReductiveAction R O) (T : DilationCharacter J)
  (Q : MatrixLabels L O)

abbrev cobarDiagram : SplitDiagram J DGCat :=
  (L.formsAction K T False).matrixDiagram Q

abbrev exteriorDiagram : SplitDiagram J DGCat :=
  (L.formsCommutativeCoefficientsAction K T).matrixDiagram Q

abbrev compareForms (R : DilationGroup N) (L : SlotSystem J) (T : DilationCharacter J) :
    (L.forms R T False).Hom (L.formsCommutativeCoefficients R T).tensorCoefficients where
  toHom := ((SystemMap.id L R T).tensorCoefficients (p := False) (q := True) False.elim).toHom
  split c v := (DFunLike.congr_fun (L.forms_split R T c) _).trans
    (((SystemMap.id L R T).tensorCoefficients False.elim).split c v)

theorem compareForms_equivariant :
    (compareForms R L T).Equivariant L.id (L.formsAction K T False)
      (L.formsCommutativeCoefficientsAction K T).tensorCoefficients :=
  (SystemMap.compatible_id L K T).tensorCoefficients False.elim

def cobarProjection : L.cobarDiagram K T Q ⟶ L.exteriorDiagram K T Q :=
  (compareForms R L T).matrixDiagram Q.id (L.compareForms_equivariant K T)

attribute [local instance] DGCat.relativeDK

theorem cobarProjection_we : WeakEq (L.cobarProjection K T Q) := by
  refine (compareForms R L T).matrixDiagram_we Q.id (L.compareForms_equivariant K T)
    K.reductive K.reductive (fun _ => Function.injective_id) (fun _ => Function.surjective_id) ?_
  intro x
  have q := (DilationGroup.projection_quasiIso (L.reductiveAction K x).positive).quasi
  exact q

end SlotSystem

end

end OAI.RepresentationTheory.Graded
