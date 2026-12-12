import OAI.RepresentationTheory.Graded.CofreeResolution
import OAI.RepresentationTheory.Graded.EquivariantExtension
import OAI.RepresentationTheory.Graded.TensorActions

/-!
The Koszul comparison induces a functor on graded bimodules compatible with splitting.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {L : SlotSystem J} {B : SemidirectProduct S R O}
  {X Y : ChargedSystem.Doubled L S.O} {K : KernelSystem (L.exteriorAction B)}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace SlotSystem

def formsCommutativeCoefficients2 (L : SlotSystem J) (R : DilationGroup N) :
    CommutativeCoefficients J where
  A x := (L.dilationGroup2 R x).Form True
  dg x := (L.dilationGroup2 R x).form True
  map hf := (L.transition2 R hf).forms True
  dmap hf := (L.transition2 R hf).dforms True
  map_id _ := by rw [L.transition2_id, DilationHom.forms_id]
  map_comp _ _ _ := by rw [L.transition2_comp, DilationHom.forms_comp]
  scalar_of_empty {x} hx := by
    have := L.empty_of_empty hx
    exact (L.dilationGroup2 R x).blank_form True
  super x := (L.dilationGroup2 R x).g_super True trivial
  inj hp := (L.restrictSlots2 R hp).forms True
  dinj hp := (L.restrictSlots2 R hp).dforms True
  inj_id _ := by rw [L.restrictSlots2_id, DilationHom.forms_id]
  inj_comp _ _ _ := by rw [L.restrictSlots2_comp, DilationHom.forms_comp]
  square hf hg hp hq e := DilationHom.squared (L.transition2_square R hf hg hp hq e) True
  cuts c := (L.productDiagram2 R c).externalTensor.bijective

theorem formsCommutativeCoefficients2_split (L : SlotSystem J) (R : DilationGroup N)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) :
    (L.formsCommutativeCoefficients2 R).split c = (L.productDiagram2 R c).split True :=
  AlgHom.ext fun v =>
    ((L.formsCommutativeCoefficients2 R).merge_bijective c).1
      ((((L.formsCommutativeCoefficients2 R).splitIso c).symm_apply_apply v).trans
        (DFunLike.congr_fun (L.productDiagram2 R c).merge_split v).symm)

end SlotSystem

namespace KoszulFunctor
open SemidirectProduct

section
variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
variable {P' N' G' : Type} [Group P'] [Group N'] [Group G']
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
    {B' : SemidirectProduct S' R' O'}
variable {P'' N'' G'' : Type} [Group P''] [Group N''] [Group G'']
  {S'' : DilationGroup P''} {R'' : DilationGroup N''} {O'' : CoordinateRing G''}
    {B'' : SemidirectProduct S'' R'' O''}

variable {ρ : RationalRep S.O U} {σ : RationalRep S'.O V} {θ : RationalRep S''.O W}
    {k : S'.CompatibleAction D σ} {m : S''.CompatibleAction E θ}
    {s : DgAction (R.form True) (tensorCx (B'.fullCE k) (B''.fullCE m))}
    {Q : ProductDiagram R R' R''}

theorem gen_twistingIdentity (B : SemidirectProduct S R O) (h : S.CompatibleAction C ρ) :
    (B.rowDgAction h).TwistingIdentity (B.compatibleAction h) (constantInclusion R U) := by
  rw [DgAction.twistingIdentity_iff, B.rowDgAction_self]
  exact ChainCompatible.id _

theorem extendGenerators_chainCompatible (B : SemidirectProduct S R O) (h : S.CompatibleAction C ρ)
    (hs : Q.TensorActionCompatible (B'.rowDgAction k) (B''.rowDgAction m) s)
    {l : U →ₗ[ℂ] V ⊗[ℂ] W}
    (lk : ChainCompatible C (tensorCx D E) l)
    (e : (B.onN ρ).Intertwines (Q.pair (B'.onN σ) (B''.onN θ)) l) :
    ChainCompatible (B.fullCE h) (tensorCx (B'.fullCE k) (B''.fullCE m)) (extendGenerators s l) :=
  (twistingIdentity_comp (fit := B.compatibleAction h)
    (Q.twistingIdentity hs (gen_twistingIdentity B' k) (gen_twistingIdentity B'' m)) e lk).chainCompatible

end

variable (B) (h : X.CompatibleDilation S)
    {x y a b : J} {p : x ⟶ a} {q : x ⟶ b}

abbrev untwistedSystem (_B : SemidirectProduct S R O) (X : ChargedSystem.Doubled L S.O) :
    ChargedSystem J :=
  ChargedSystem.tensorWithDiagram (L.formsCommutativeCoefficients2
      R).tensorCoefficients.chainDiagram X.toChargedSystem

abbrev tensorAction (c : Cuts p q) (j k : Bool) :
    DgAction ((L.dilationGroup2 R x).form True)
      (tensorCx ((L.split2 B a).fullCE (h a j)) ((L.split2 B b).fullCE (h b k))) :=
  (L.productDiagram2 R c).dgAction (KoszulFunctor.formAction B h a j)
    (KoszulFunctor.formAction B h b k)

theorem tensorActionCompatible (c : Cuts p q) (j k : Bool) :
    (L.productDiagram2 R c).TensorActionCompatible (KoszulFunctor.formAction B h a j)
      (KoszulFunctor.formAction B h b k) (tensorAction B h c j k) :=
  (L.productDiagram2 R c).tensorActionCompatible _ _

theorem splitMap (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    chainMap ((untwistedSystem B X).split c w) =
      extendGenerators (tensorAction B h c j k) (chainMap (X.split c w)) := by
  refine LinearMap.ext fun v => ?_
  change (L.dilationGroup2 R x).Form True ⊗[ℂ] X.obj x i at v
  induction v with
  | add => rw [map_add, map_add]; congr 1
  | tmul u t =>
    have D :
        chainMap ((L.formsCommutativeCoefficients2 R).tensorCoefficients.chainDiagram.split c) u =
        (L.productDiagram2 R c).split True u :=
      DFunLike.congr_fun (L.formsCommutativeCoefficients2_split R c) u
    have z :=
      ChargedSystem.tensorWithDiagram_split_tmul (L.formsCommutativeCoefficients2
          R).tensorCoefficients.chainDiagram X.toChargedSystem c w u t
    rw [D] at z
    refine z.trans ?_
    exact (extendGenerators_tmul (tensorActionCompatible B h c j k) _ u t).symm

def koszulResolution : ChargedSystem.ChangeDifferential (untwistedSystem B X) where
  cx x d := (L.split2 B x).fullCE (h x d)
  grading x d := by
    change _ = (tensorCx _ _).toGrading
    rw [tensorCx_levels, (L.split2 B x).levels_fullCE]
    rfl
  map {x y} _ hf d :=
    (L.splitSystemMap2 B hf).raw_chainCompatible (h x d) (h y d)
      (X.act_map hf d) (chainCompatible_map (X.map hf d))
  unit {x} he := by
    have := L.empty_of_empty he
    exact (chainCompatible_map ((untwistedSystem B X).unit he)).comp
      ((L.split2 B x).blank_chainCompatible (h x false))
  split {x a b} _ _ c i j k w := by
    rw [splitMap B h]
    exact extendGenerators_chainCompatible (L.split2 B x) (h x i) (tensorActionCompatible B h c j k)
      (chainCompatible_map (X.split c w)) (fun g z => X.act_split c w _ z)

def chargedForms : ChargedForms B h where
  untwistedSystem := ChargedSystem.changeDifferential (koszulResolution B h)
  obj := rfl

private theorem chainCompatible_read {U V : Type}
    [AddCommGroup U] [AddCommGroup V] [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ U} {E : Complex ℂ V} {l : U →ₗ[ℂ] V}
    (k : ChainCompatible D E l) {g : U →ₗ[ℂ] V} (hg : g = l) :
    g = k.map.map := hg

private theorem splitMap_transfer (W : ChargedSystem J) (r : ChargedSystem.ChangeDifferential W)
    (c : Cuts p q) {i j k} (w : ChargeSplit i j k)
    (g : W.obj x i →ₗ[ℂ] W.obj a j ⊗[ℂ] W.obj b k)
    (hg : g = chainMap (W.split c w)) :
    g = chainMap ((ChargedSystem.changeDifferential r).split c w) :=
  chainCompatible_read (r.split c w) hg

theorem splitMap_inv (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    extendGenerators (tensorAction B h c j k) (chainMap (X.split c w)) =
      chainMap ((chargedForms B h).chargedSystem.split c w) :=
  splitMap_transfer _ (koszulResolution B h) c w _ (splitMap B h c w).symm

def actionOnForms : ActionOnForms B h where
  chargedForms := chargedForms B h
  map_gen {x y} _ hf d u := by
    change (L.splitSystemMap2 B hf).raw (chainMap (X.map hf d)) (1 ⊗ₜ[ℂ] u) = _
    rw [Map.raw_tmul, map_one]
    rfl
  unit_gen {x} he u := by
    change (L.formsCommutativeCoefficients2 R).emptyEquiv he 1 • chainMap (X.unit he) u =
      chainMap (X.unit he) u
    rw [map_one, one_smul]
  split_gen c _ _ _ w u := by
    rw [← splitMap_inv]
    exact extendGenerators_gen _ _ _
  act_map hf d := (L.splitSystemMap2 B hf).raw_diagonalAction (X.act_map hf d)
  act_split {x a b} _ _ c i j k w g t := by
    rw [← splitMap_inv]
    exact extendGenerators_spin (L.split2 B x) (h x i) (tensorActionCompatible B h c j k)
      g _ _ (L.productDiagram2_ad B c g) (X.act_split c w _) t

theorem splitMap_carries (c : Cuts p q) {i j k} (w : ChargeSplit i j k) :
    (KoszulFunctor.formAction B h x i).Carries (tensorAction B h c j k) id
      (chainMap ((actionOnForms B h).doubled.split c w)) := by
  change (KoszulFunctor.formAction B h x i).Carries (tensorAction B h c j k) id
    (chainMap ((chargedForms B h).chargedSystem.split c w))
  rw [← splitMap_inv]
  exact extendGenerators_carries _ _ _ _

theorem compatibleAction :
    ReadyDgAction B (actionOnForms B h).doubled (KoszulFunctor.formAction B h) where
  act x d g := (L.split2 B x).diagonalAction_carries (h x d) g
  map {x y} _ hf d := (L.splitSystemMap2 B hf).raw_carries (h x d) (h y d) (chainMap (X.map hf d))
  split c _ j k w := ⟨_, tensorActionCompatible B h c j k, splitMap_carries B h c w⟩

abbrev bimoduleStructure (x d) := (KoszulFunctor.formAction B h x d).toBimoduleActions

theorem paired (x d) :
    (KoszulFunctor.formAction B h x d).RestrictsToBimodule (bimoduleStructure B h x d) :=
  (KoszulFunctor.formAction B h x d).match_toBrace

def gradedBimodules : GradedBimodules (L.exteriorAction B) (actionOnForms B h).doubled where
  equivariantComplex x d := (L.split2 B x).equivariantComplex (h x d)
  bimoduleActions := bimoduleStructure B h
  bimoduleActions_act x d g :=
    ((paired B h x d).carries_act_iff B g
      ((L.split2 B x).equivariantComplex (h x d) g).grade).mp ((KoszulFunctor.compatibleAction B h).act x d g)
  bimoduleActions_map {x y} _ hf d :=
    ((paired B h x d).carries_map_iff (paired B h y d) hf
      (chainCompatible_map ((actionOnForms B h).doubled.map hf d)).grade).mp ((KoszulFunctor.compatibleAction B h).map hf d)
  left_split {x a b} _ _ c i j k w :=
    (((paired B h x i).carries_split_iff (paired B h a j) (paired B h b k) c
      (chainCompatible_map ((actionOnForms B h).doubled.split c w)).grade).mp (splitMap_carries B h c w)).1
  right_split {x a b} _ _ c i j k w :=
    (((paired B h x i).carries_split_iff (paired B h a j) (paired B h b k) c
      (chainCompatible_map ((actionOnForms B h).doubled.split c w)).grade).mp (splitMap_carries B h c w)).2

def comparisonData : ComparisonData B h where
  actionOnForms := actionOnForms B h
  gradedBimodules := gradedBimodules B h
  dgAction := KoszulFunctor.formAction B h
  track := paired B h
  actOn_tmul _ _ _ _ _ := rfl

variable {B}

theorem induced (k : Y.CompatibleDilation S) (f : X.Hom Y) :
    CompatibleMap (gradedBimodules B h) (gradedBimodules B k)
      (fun x d => (chainMap (f.app x d)).lTensor _) := by
  have lk x d := (L.split2 B x).fullCE_coeff (h x d) (k x d)
    (f.equi x d) (chainCompatible_map (f.app x d))
  have ca x d := (L.split2 B x).coeff_carries (h x d) (k x d) (chainMap (f.app x d))
  exact compatibleMap (KoszulFunctor.compatibleAction B h) (KoszulFunctor.compatibleAction B k)
    ((actionOnForms B k).drop f)
    (fun _ _ _ => rfl) ca lk (fun x d =>
      ((paired B h x d).carries_id_iff (paired B k x d) (lk x d).grade).mp (ca x d))

variable (v : KoszulComparison B X K)

theorem compatible_original : ReadyDgAction B K.toDoubled v.action where
  act x d g := K.carries_act (v.matchesDgAction x d) g
  map {x y} _ hf d := K.carries_map (v.matchesDgAction x d) (v.matchesDgAction y d) hf
  split {x a b} _ _ c i j k w :=
    ⟨_, (L.productDiagram2 R c).tensorActionCompatible _ _,
      K.carries_split (v.matchesDgAction x i) (v.matchesDgAction a j) (v.matchesDgAction b k) c w⟩

theorem counits :
    CompatibleMap (gradedBimodules B v.compatibleAction) (gradedBimodulesOf K)
      (fun x d => (v.action x d).extend (v.comparisonMap x d)) := by
  have drop : EquivariantComparison B X K.toDoubled v.comparisonMap :=
    ⟨v.equi, v.map, v.unit, v.split⟩
  have lk x d := (v.twistingIdentity x d).chainCompatible
  have ca x d :=
    (L.split2 B x).extend_carries (v.compatibleAction x d) (v.action x d) (v.comparisonMap x d)
  exact compatibleMap (KoszulFunctor.compatibleAction B v.compatibleAction)
    (compatible_original v) drop
    (fun x d _ => (v.action x d).one _) ca lk (fun x d =>
      ((paired B v.compatibleAction x d).carries_id_iff (v.matchesDgAction x d) (lk x d).grade).mp (ca x d))

end KoszulFunctor

def koszulFunctor (L : SlotSystem J) (B : SemidirectProduct S R O) : KoszulTransfer L B where
  comparisonData := KoszulFunctor.comparisonData B
  spectral := KoszulFunctor.counits
  induced := KoszulFunctor.induced

end

end OAI.RepresentationTheory.Graded
