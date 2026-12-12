import OAI.RepresentationTheory.Graded.BimoduleRestriction
import OAI.RepresentationTheory.Graded.Restriction

/-!
Interchanging factors in a tensor product and restricting graded actions to the two sides.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG

set_option backward.isDefEq.respectTransparency false

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ U} {E : Complex ℂ V}

namespace IsChainPairing
variable {W : Type} [AddCommGroup W] [Module ℂ W] {C : Complex ℂ W}
    {f : U →ₗ[ℂ] V →ₗ[ℂ] W} (h : IsChainPairing D E C f)

/-- Swap arguments of a pairing, with sign. -/
def swap : V →ₗ[ℂ] U →ₗ[ℂ] W :=
  h.pair.braided.e

theorem ok_swap : IsChainPairing E D C h.swap := pair_ok h.pair.braided

theorem swap_on {i j} {u : U} {v : V} (hu : u ∈ D.component i) (hv : v ∈ E.component j) :
    h.swap v u = koszulSign i j • f u v :=
  h.pair.braided_apply hu hv

theorem swap_one {i} {u : U} (hu : u ∈ D.component i) (v : V) :
    h.swap v u = f u (scale E.toGrading (signElement i) v) := by
  induction v using E.toGrading.induction with
  | A => simp [*]
  | H j v hv => rw [swap_on h hu hv,scale_signElement hv,map_smul]

theorem swap_two {j} {v : V} (hv : v ∈ E.component j) (u : U) :
    h.swap v u = f (scale D.toGrading (signElement j) u) v := by
  induction u using D.toGrading.induction with
  | A => simp [*]
  | H i u hu =>
    rw [swap_on h hu hv, scale_signElement hu, map_smul, LinearMap.smul_apply, koszulSign_comm]

end IsChainPairing

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B}

private theorem swap_mul (hf : (underlyingGrading F).Supercommutative) (a b : A) :
    (pair_mul F).swap a b = a*b := by
  induction a using F.toGrading.induction with
  | A => simp [*,add_mul]
  | H i a ha => exact ((pair_mul F).swap_two ha b).trans (hf.mul_eq_sign_swap ha b).symm

namespace DgAction

def GradedCommutes (s : DgAction F D) (t : DgAction T D) : Prop :=
  ∀ ⦃i b⦄, b ∈ T.component i → ∀ a u,
    t.action b (s.action a u) = s.action (scale F.toGrading (signElement i) a) (t.action b u)

variable {s : DgAction F D} {t : DgAction T D}

theorem GradedCommutes.pull {M : Type} [Ring M] [_root_.Algebra ℂ M]
    {R : DGAlgebra ℂ M} (h : (underlyingGrading R).Supercommutative) (w : DgAction R D)
    {f : A →ₐ[ℂ] M} {g : B →ₐ[ℂ] M}
    (hf : IsDGMap F R f) (hg : IsDGMap T R g) :
    (w.pull hf).GradedCommutes (w.pull hg) := by
  intro i b hb a u
  rw [pull_action, pull_action, pull_action, pull_action, ← w.mul, ← w.mul]
  exact congrArg (fun x => w.action x u)
    ((h.cross hg.graded hf.graded).mul_eq_sign_swap hb a)

/-- A pair gives a bimodule. -/
def GradedCommutes.bimoduleActions {t : DgAction F D} (h : s.GradedCommutes t)
    (hf : (underlyingGrading F).Supercommutative) :
    BimoduleActions F D where
  left := s.action
  right := t.chainPairing.swap
  left_ok := s.chainPairing
  right_ok := t.chainPairing.ok_swap
  left_one := s.one
  right_one u := by
    rw [t.chainPairing.swap_one (underlyingGrading F).unit, signElement_zero, RationalRep.one,
        t.one]
  left_mul := s.mul
  right_mul u a b := by
    rw [← swap_mul hf]
    exact Pairing.braided_assoc (pair_mul F).pair t.chainPairing.pair t.chainPairing.pair
      t.chainPairing.pair t.mul b a u
  middle a u b := by
    induction b using F.toGrading.induction with
    | A => simp [*]
    | H i b hb =>
      rw [t.chainPairing.swap_one hb, t.chainPairing.swap_one hb, s.scale_action_both, h hb,
        scale_signElement_signElement_apply]

end DgAction

namespace BimoduleActions

variable (c : BimoduleActions F D)

def firstDgAction : DgAction F D :=
  ⟨c.left, c.left_ok, c.left_one, c.left_mul⟩

def secondDgAction (hf : (underlyingGrading F).Supercommutative) : DgAction F D where
  action := c.right_ok.swap
  chainPairing := c.right_ok.ok_swap
  one u := by
    rw [c.right_ok.swap_two (underlyingGrading F).unit, signElement_zero, RationalRep.one,
        c.right_one]
  mul a b u := by
    rw [← swap_mul hf]
    exact (Pairing.braided_assoc c.right_ok.pair (pair_mul F).pair
        c.right_ok.pair c.right_ok.pair (fun _ _ _ => (c.right_mul ..).symm) u b a).symm

theorem secondDgAction_actOn (hf : (underlyingGrading F).Supercommutative)
    {i} {b : A} (hb : b ∈ F.component i) (u : U) :
    (c.secondDgAction hf).action b u = c.right (scale D.toGrading (signElement i) u) b :=
  c.right_ok.swap_two hb u

theorem across (hf : (underlyingGrading F).Supercommutative) :
    c.firstDgAction.GradedCommutes (c.secondDgAction hf) := by
  intro i b hb a u
  rw [c.secondDgAction_actOn hf hb, c.secondDgAction_actOn hf hb, c.firstDgAction.scale_action_both]
  exact (c.middle ..).symm

end BimoduleActions

namespace DgAction

variable (s : DgAction F D) (t : DgAction T D)
open GradedTensor

private def productAction :
    GradedTensor (underlyingGrading F) (underlyingGrading T) →ₗ[ℂ] U →ₗ[ℂ] U :=
  GradedTensor.lift _ _ ((LinearMap.llcomp ℂ U U U).compl₁₂ s.action t.action)

private theorem productAction_on (a : A) (b : B) (u : U) :
    productAction s t (tmul _ _ a b) u = s.action a (t.action b u) := rfl

private theorem productAction_ok :
    IsChainPairing (GradedTensor.dg F T).toComplex D D (productAction s t) where
  grade := by
    apply graded₂_iff.mpr
    intro z x u
    induction x using GradedTensor.induction with
    | zero => simp
    | add => simp [*]
    | tmul a b =>
      rw [graded₂_iff.mp (pair_dg F T).grade z a b,
        productAction_on, productAction_on, s.scale_action_both, t.scale_action_both]
  d x u := by
    induction x using GradedTensor.induction with
    | zero => simp
    | add =>
      simp only [map_add, LinearMap.add_apply, *]
      abel
    | tmul a b =>
      rw [d_tmul, (pair_dg F T).grade.flip,
        map_add, LinearMap.add_apply, productAction_on, productAction_on, productAction_on, productAction_on,
        s.chainPairing.d, t.chainPairing.d, map_add, add_assoc]

variable {s t}

/-- A pair acts via signed tensor product. -/
def GradedCommutes.bundle (h : s.GradedCommutes t) : DgAction (GradedTensor.dg F T) D where
  action := productAction s t
  chainPairing := productAction_ok s t
  one u := by rw [← tmul_one, productAction_on, t.one, s.one]
  mul x y u := by
    induction x using induction_right with
    | zero => simp
    | add => simp [add_mul, *]
    | on i a b hb =>
      induction y using GradedTensor.induction with
      | zero => simp
      | add => simp [mul_add, *]
      | tmul =>
        rw [tmul_mul hb, productAction_on, productAction_on, productAction_on, h hb, s.mul, t.mul]
        rfl

theorem GradedCommutes.bundle_on (h : s.GradedCommutes t) (a : A) (b : B) (u : U) :
    h.bundle.action (tmul _ _ a b) u = s.action a (t.action b u) := rfl

theorem GradedCommutes.bundle_left (h : s.GradedCommutes t) (a : A) (u : U) :
    h.bundle.action (GradedTensor.left _ _ a) u = s.action a u :=
  (h.bundle_on a 1 u).trans (by rw [t.one])

theorem GradedCommutes.bundle_right (h : s.GradedCommutes t) (b : B) (u : U) :
    h.bundle.action (GradedTensor.right _ _ b) u = t.action b u :=
  (h.bundle_on 1 b u).trans (by rw [s.one])

end DgAction

variable {N : Type} [Group N] {R : DilationGroup N}

namespace BimoduleActions

variable (c : BimoduleActions (R.form True) D)

/-- Module action upstairs, via Künneth. -/
def toDgAction : DgAction ((R.prod R).form True) D :=
  (c.across (R.g_super True trivial)).bundle.pull (R.productDiagram.dsplit True)

theorem toDgAction_restrictsToBimodule : c.toDgAction.RestrictsToBimodule c where
  left a u := by
    rw [toDgAction, DgAction.pull_action]
    have e : R.productDiagram.split True ((DilationGroup.DilationMap.fst R R).formMap id a) =
        GradedTensor.left _ _ a :=
      DFunLike.congr_fun (R.productDiagram.split_fst True) a
    rw [e, DgAction.GradedCommutes.bundle_left]
    rfl
  right {i} {a} ha u := by
    rw [toDgAction, DgAction.pull_action]
    have e : R.productDiagram.split True ((DilationGroup.DilationMap.snd R R).formMap id a) =
        GradedTensor.right _ _ a :=
      DFunLike.congr_fun (R.productDiagram.split_snd True) a
    rw [e, DgAction.GradedCommutes.bundle_right]
    exact c.secondDgAction_actOn _ ha u

end BimoduleActions

namespace DgAction

variable (s : DgAction ((R.prod R).form True) D)

/-- Two actions downstairs, via projection pullbacks and symmetry. -/
def toBimoduleActions : BimoduleActions (R.form True) D :=
  (GradedCommutes.pull ((R.prod R).g_super True trivial) s
    (R.fst.dforms True) (R.snd.dforms True)).bimoduleActions (R.g_super True trivial)

theorem toBimoduleActions_right {i} {a : R.Form True} (ha : a ∈ (R.formGrading True).component i)
    (u : U) :
    s.toBimoduleActions.right u a =
      s.action (R.snd.forms True a) (scale D.toGrading (signElement i) u) :=
  (s.pull (R.snd.dforms True)).chainPairing.swap_one ha u

theorem match_toBrace : s.RestrictsToBimodule s.toBimoduleActions where
  left _ _ := rfl
  right {i} {a} ha u := by
    rw [s.toBimoduleActions_right ha, scale_signElement_signElement_apply]

end DgAction

/-! ## `DgAction` at a cut -/

namespace ProductDiagram

variable {N' M : Type} [Group N'] [Group M]
    {R' : DilationGroup N'} {S : DilationGroup M}
    (C : ProductDiagram R R' S)
    (s : DgAction (R'.form True) D) (t : DgAction (S.form True) E)

def dgAction : DgAction (R.form True) (tensorCx D E) :=
  (s.tensor t).pull (C.dsplit True)

end ProductDiagram

end

end OAI.RepresentationTheory.Graded

/-! ## Compatibilities at slot transitions -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

set_option backward.isDefEq.respectTransparency false

section Slots

variable {N N' N'' : Type} [Group N] [Group N'] [Group N'']
    {R : DilationGroup N} {S : DilationGroup N'} {T : DilationGroup N''}
    {W U V : Type} [AddCommGroup W] [AddCommGroup U] [AddCommGroup V]
    [Module ℂ W] [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ W} {E : Complex ℂ U} {F : Complex ℂ V}

theorem ProductDiagram.tensorActionCompatible (C : ProductDiagram R S T)
    (s : DgAction (S.form True) E) (t : DgAction (T.form True) F) :
    C.TensorActionCompatible s t (C.dgAction s t) :=
  fun _ _ => rfl

namespace DgAction.RestrictsToBimodule
open GradedTensor
variable {s : DgAction ((S.prod S).form True) E} {t : DgAction ((T.prod T).form True) F}
    {br : BimoduleActions (S.form True) E} {br' : BimoduleActions (T.form True) F}

private theorem fst_pure (ms : s.RestrictsToBimodule br) (mt : t.RestrictsToBimodule br')
    {j} {b : T.Form True} (hb : b ∈ (T.formGrading True).component j)
    (a : S.Form True) (u : U) (v : V) :
    (s.tensor t).action (tmul _ _ (S.fst.forms True a) (T.fst.forms True b))
      (u ⊗ₜ[ℂ] v) =
    tensorPair (T.formGrading True) E.toGrading br.left br'.left
      (a ⊗ₜ[ℂ] b) (u ⊗ₜ[ℂ] v) := by
  have h : T.fst.forms True b ∈ ((T.prod T).formAlgebraGrading True).component j :=
    (T.fst.dforms True).graded hb
  rw [tensor_action_tmul _ _ h,ms.first,mt.first,tensor_left _ _ hb]

private theorem snd_pure (ms : s.RestrictsToBimodule br) (mt : t.RestrictsToBimodule br')
    {i j} {a : S.Form True} (ha : a ∈ (S.formGrading True).component i)
    {b : T.Form True} (hb : b ∈ (T.formGrading True).component j)
    (u : U) (v : V) :
    (s.tensor t).action (tmul _ _ (S.snd.forms True a) (T.snd.forms True b))
      (u ⊗ₜ[ℂ] v) =
    tensorPair F.toGrading (S.formGrading True) br.right br'.right
      (scale (tensorL E.toGrading F.toGrading) (signElement (i+j)) (u ⊗ₜ[ℂ] v))
      (a ⊗ₜ[ℂ] b) := by
  have h : T.snd.forms True b ∈ ((T.prod T).formAlgebraGrading True).component j :=
    (T.snd.dforms True).graded hb
  rw [tensor_action_tmul _ _ h, ms.second ha, mt.second hb,
    scale_tmul, tensor_right _ _ ha, signElement_add,
    RationalRep.mul, RationalRep.mul, scale_signElement_signElement_apply]

private abbrev leftTensor (br : BimoduleActions (S.form True) E)
    (br' : BimoduleActions (T.form True) F) :
    GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True) →ₗ[ℂ]
      (U ⊗[ℂ] V) →ₗ[ℂ] U ⊗[ℂ] V :=
  tensorPair (T.formGrading True) E.toGrading br.left br'.left

private abbrev rightTensor (br : BimoduleActions (S.form True) E)
    (br' : BimoduleActions (T.form True) F) :
    (U ⊗[ℂ] V) →ₗ[ℂ] GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True) →ₗ[ℂ]
      U ⊗[ℂ] V :=
  tensorPair F.toGrading (S.formGrading True) br.right br'.right

private theorem tensor_first (ms : s.RestrictsToBimodule br) (mt : t.RestrictsToBimodule br')
    (x : GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True)) (w : U ⊗[ℂ] V) :
    (s.tensor t).action
      ((S.fst.dforms True).tensorMap (T.fst.dforms True) x) w =
    leftTensor br br' x w := by
  induction x using induction_right with
  | zero => simp
  | add => simp [*]
  | on j a b hb =>
    induction w with
    | add => simp [*]
    | tmul u v =>
      rw [IsDGMap.tensorMap, bimap_tmul]
      exact ms.fst_pure mt hb a u v

private theorem tensor_second (ms : s.RestrictsToBimodule br) (mt : t.RestrictsToBimodule br')
    {i} {x : GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True)}
    (hx : x ∈ (gra (S.formAlgebraGrading True) (T.formAlgebraGrading True)).component i)
      (w : U ⊗[ℂ] V) :
    (s.tensor t).action
      ((S.snd.dforms True).tensorMap (T.snd.dforms True) x) w =
    rightTensor br br' (scale (tensorCx E F).toGrading (signElement i) w) x := by
  refine degree_induction hx (by simp) ?_ ?_
  · intro x y ih ih'; simp [ih, ih']
  · rintro j k rfl a ha b hb
    induction w with
    | add => simp [*]
    | tmul u v =>
      rw [IsDGMap.tensorMap, bimap_tmul]
      exact ms.snd_pure mt ha hb u v

variable {r : DgAction ((R.prod R).form True) D} {base : BimoduleActions (R.form True) D}

theorem carries_tensor_iff
    (m : r.RestrictsToBimodule base) (ms : s.RestrictsToBimodule br)
      (mt : t.RestrictsToBimodule br')
    {l : W →ₗ[ℂ] U ⊗[ℂ] V}
    (hl : Graded.PreservesDegree D.toGrading (tensorCx E F).toGrading l)
    {p : R.Form True →ₐ[ℂ] GradedTensor (S.formAlgebraGrading True) (T.formAlgebraGrading True)}
    (hp : IsDGMap (R.form True) (dg (S.form True) (T.form True)) p)
    (q : (R.prod R).Form True →ₐ[ℂ] GradedTensor ((S.prod S).formAlgebraGrading True)
        ((T.prod T).formAlgebraGrading True))
    (fst : ∀ a, q (R.fst.forms True a) =
      (S.fst.dforms True).tensorMap (T.fst.dforms True) (p a))
    (snd : ∀ a, q (R.snd.forms True a) =
      (S.snd.dforms True).tensorMap (T.snd.dforms True) (p a)) :
    r.Carries (s.tensor t) q l ↔
      (∀ a w, l (base.left a w) =
        tensorPair (T.formGrading True) E.toGrading br.left br'.left (p a) (l w)) ∧
      (∀ w a, l (base.right w a) =
        tensorPair F.toGrading (S.formGrading True) br.right br'.right (l w) (p a)) := by
  refine m.carries_iff (s.tensor t) hl q
    (fun a v => leftTensor br br' (p a) v)
    (fun v => rightTensor br br' v ∘ₗ p.toLinearMap) ?_ ?_
  · intro a v
    rw [fst]
    exact ms.tensor_first mt _ v
  · intro i a ha v
    rw [snd]
    exact ms.tensor_second mt (hp.graded ha) v

end DgAction.RestrictsToBimodule

end Slots

open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

variable {N P G : Type} [Group N] [Group P] [Group G]
    {R : DilationGroup N} {S : DilationGroup P} {O : CoordinateRing G}
    {L : SlotSystem J} {B : SemidirectProduct S R O}
    {f : x ⟶ y} {p : x ⟶ a} {q : x ⟶ b}

namespace SlotSystem
variable (L R)

theorem lowSide_transition (hf : Active f) :
    (L.dilationGroup R x).fst.comp (L.transition2 R hf) =
      (L.transition R (.none J) f).comp (L.dilationGroup R y).fst := by
  rw [← L.activePull_eq R hf]; rfl

theorem highSide_transition (hf : Active f) :
    (L.dilationGroup R x).snd.comp (L.transition2 R hf) =
      (L.transition R (.none J) f).comp (L.dilationGroup R y).snd := by
  rw [← L.activePull_eq R hf]; rfl

theorem lowSide_split (c : Cuts p q) (u) :
    (L.productDiagram2 R c).split True ((L.dilationGroup R x).fst.forms True u) =
      ((L.dilationGroup R a).fst.dforms True).tensorMap
        ((L.dilationGroup R b).fst.dforms True) ((L.formsCommutativeCoefficients R (.none J)).split
            c u) := by
  rw [L.forms_split]
  exact (L.productDiagram R (.none J) c).natural (L.productDiagram2 R c).toCommutingMaps
    (L.dilationGroup R x).fst (L.dilationGroup R a).fst (L.dilationGroup R b).fst
    (DilationHom.ext fun _ => rfl) (DilationHom.ext fun _ => rfl) (fun t : True => t) u

theorem highSide_split (c : Cuts p q) (u) :
    (L.productDiagram2 R c).split True ((L.dilationGroup R x).snd.forms True u) =
      ((L.dilationGroup R a).snd.dforms True).tensorMap
        ((L.dilationGroup R b).snd.dforms True) ((L.formsCommutativeCoefficients R (.none J)).split
            c u) := by
  rw [L.forms_split]
  exact (L.productDiagram R (.none J) c).natural (L.productDiagram2 R c).toCommutingMaps
    (L.dilationGroup R x).snd (L.dilationGroup R a).snd (L.dilationGroup R b).snd
    (DilationHom.ext fun _ => rfl) (DilationHom.ext fun _ => rfl) (fun t : True => t) u

end SlotSystem

namespace DgAction.RestrictsToBimodule

variable {W U V : Type} [AddCommGroup W] [AddCommGroup U] [AddCommGroup V]
    [Module ℂ W] [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ W} {E : Complex ℂ U} {F : Complex ℂ V}
    {s : DgAction ((L.dilationGroup2 R x).form True) D}
    {br : BimoduleActions ((L.dilationGroup R x).form True) D}

theorem carries_map_iff
    {t : DgAction ((L.dilationGroup2 R y).form True) E}
    {br' : BimoduleActions ((L.dilationGroup R y).form True) E}
    (m : s.RestrictsToBimodule br) (m' : t.RestrictsToBimodule br') (hf : Active f)
    {l : W →ₗ[ℂ] U}
    (hl : Graded.PreservesDegree D.toGrading E.toGrading l) :
    s.Carries t ((L.transition2 R hf).forms True) l ↔
      br.Tracks br' ((L.formsCommutativeCoefficients R (.none J)).map hf)
        ((L.formsCommutativeCoefficients R (.none J)).map hf) l :=
  m.carries_dilationHom_iff m' hl _ _ _ (L.lowSide_transition R hf) (L.highSide_transition R hf)

theorem carries_split_iff
    {sa : DgAction ((L.dilationGroup2 R a).form True) E}
    {sb : DgAction ((L.dilationGroup2 R b).form True) F}
    {ba : BimoduleActions ((L.dilationGroup R a).form True) E}
    {bb : BimoduleActions ((L.dilationGroup R b).form True) F}
    (m : s.RestrictsToBimodule br) (ma : sa.RestrictsToBimodule ba) (mb : sb.RestrictsToBimodule bb)
    (c : Cuts p q)
    {l : W →ₗ[ℂ] U ⊗[ℂ] V}
    (hl : Graded.PreservesDegree D.toGrading (tensorCx E F).toGrading l) :
    s.Carries ((L.productDiagram2 R c).dgAction sa sb) id l ↔
      (∀ u w, l (br.left u w) =
        tensorPair ((L.formsCommutativeCoefficients R (.none J)).dg b).toGrading E.toGrading ba.left
          bb.left
          ((L.formsCommutativeCoefficients R (.none J)).split c u) (l w)) ∧
      (∀ w u, l (br.right w u) =
        tensorPair F.toGrading ((L.formsCommutativeCoefficients R (.none J)).dg a).toGrading
          ba.right bb.right
          (l w) ((L.formsCommutativeCoefficients R (.none J)).split c u)) :=
  m.carries_tensor_iff ma mb hl ((L.formsCommutativeCoefficients R (.none J)).dsplit c)
    ((L.productDiagram2 R c).split True)
    (L.lowSide_split R c) (L.highSide_split R c)

end DgAction.RestrictsToBimodule

namespace KernelSystem
open EntryTest
variable (K : KernelSystem (L.exteriorAction B))

theorem carries_map
    {d}
    {s : DgAction ((L.dilationGroup2 R x).form True) (K.obj x d).cx}
    {t : DgAction ((L.dilationGroup2 R y).form True) (K.obj y d).cx}
    (m : s.RestrictsToBimodule (K.bimoduleActions x d)) (m' : t.RestrictsToBimodule
        (K.bimoduleActions y d))
    (hf : Active f) :
    s.Carries t ((L.transition2 R hf).forms True) (chainMap (K.map hf d)) :=
  (m.carries_map_iff m' hf (chainCompatible_map (K.map hf d)).grade).mpr
    (K.bimoduleActions_map hf d)

theorem carries_split
    {i j k}
    {s : DgAction ((L.dilationGroup2 R x).form True) (K.obj x i).cx}
    {sa : DgAction ((L.dilationGroup2 R a).form True) (K.obj a j).cx}
    {sb : DgAction ((L.dilationGroup2 R b).form True) (K.obj b k).cx}
    (m : s.RestrictsToBimodule (K.bimoduleActions x i))
    (ma : sa.RestrictsToBimodule (K.bimoduleActions a j)) (mb : sb.RestrictsToBimodule
        (K.bimoduleActions b k))
    (c : Cuts p q) (w : ChargeSplit i j k) :
    s.Carries ((L.productDiagram2 R c).dgAction sa sb) id (chainMap (K.split c w)) :=
  (m.carries_split_iff ma mb c (l := chainMap (K.split c w))
    (chainCompatible_map (K.split c w)).grade).mpr ⟨K.left_split c w, K.right_split c w⟩

end KernelSystem

end

end OAI.RepresentationTheory.Graded
