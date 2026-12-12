import OAI.RepresentationTheory.Graded.KoszulTransfer

/-!
Compatibility between a product action and its two restrictions as bimodule actions.
-/

/-! ## Matching the two actions -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

section
open OAI.Algebra.BigradedComplex Algebraic

set_option backward.isDefEq.respectTransparency false

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

namespace DilationGroup
variable (R)

abbrev fst : DilationHom (R.prod R) R := ⟨_, .fst R R⟩

abbrev snd : DilationHom (R.prod R) R := ⟨_, .snd R R⟩

abbrev diagonalHom : DilationHom R (R.prod R) := ⟨_, (DilationMap.id R).pair (.id R)⟩

theorem lowSide_diagonalHom : R.fst.comp R.diagonalHom = DilationHom.id R :=
  DilationHom.ext fun _ => rfl

theorem highSide_diagonalHom : R.snd.comp R.diagonalHom = DilationHom.id R :=
  DilationHom.ext fun _ => rfl

def productDiagram : ProductDiagram (R.prod R) R R where
  l := ⟨_, (DilationMap.id R).pair (.one R R)⟩
  r := ⟨_, (DilationMap.one R R).pair (.id R)⟩
  commute x y := Prod.ext
    ((mul_one x).trans (one_mul x).symm)
    ((one_mul y).trans (mul_one y).symm)
  fst := R.fst
  snd := R.snd
  fst_l _ := rfl
  fst_r _ := rfl
  snd_l _ := rfl
  snd_r _ := rfl
  both x := Prod.ext (mul_one x.1) (one_mul x.2)

/-- Generate doubles by the first and the second copies. Allow homogeneous check on second-copy
generators since they get passed under a sign. -/
@[elab_as_elim] theorem square_induction
    {P : (R.prod R).Form True → Prop} (x : (R.prod R).Form True)
    (zero : P 0) (add : ∀ v w, P v → P w → P (v+w))
    (mul : ∀ v w, P v → P w → P (v*w))
    (first : ∀ v, P (R.fst.forms True v))
    (second : ∀ i v, v ∈ (R.formGrading True).component i → P (R.snd.forms True v)) : P x := by
  obtain ⟨t, rfl⟩ := R.productDiagram.externalTensor.surjective x
  induction t using GradedTensor.induction_right with
  | zero => rw [map_zero]; exact zero
  | add v w ih ih' => rw [map_add]; exact add _ _ ih ih'
  | on i v w hw =>
    rw [ProductDiagram.externalTensor_tmul]
    exact mul _ _ (first v) (second i w hw)

end DilationGroup

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ U} {E : Complex ℂ V}

variable {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A}

theorem scale_signElement_signElement_apply (L : Grading ℂ V) (i) (v : V) :
    scale L (signElement i) (scale L (signElement i) v) = v := by
  rw [← RationalRep.mul, signElement_sq, RationalRep.one]

namespace DgAction

/-- Restriction of scalars. -/
def pull {B : Type} [Ring B] [_root_.Algebra ℂ B] {T : DGAlgebra ℂ B}
    (t : DgAction F E) {f : B →ₐ[ℂ] A} (hf : IsDGMap T F f) : DgAction T E where
  action := t.action ∘ₗ f.toLinearMap
  chainPairing := {
    grade := fun _ _ _ _ ha hx => t.chainPairing.grade (hf.graded ha) hx
    d := fun a x => by
      have e : f (flipSign T.toGrading a) = flipSign F.toGrading (f a) :=
        hf.chainCompatible.grade.scale minus a
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, e, hf.d]
      exact t.chainPairing.d _ _
  }
  one x := by simp [t.one]
  mul a b x := by simp [t.mul]

theorem pull_action {B : Type} [Ring B] [_root_.Algebra ℂ B] {T : DGAlgebra ℂ B}
    (t : DgAction F E) {f : B →ₐ[ℂ] A} (hf : IsDGMap T F f) (a : B) (x : V) :
    (t.pull hf).action a x = t.action (f a) x := rfl

namespace RestrictsToBimodule

variable {s : DgAction ((R.prod R).form True) D} {br : BimoduleActions (R.form True) D}
variable {l : U →ₗ[ℂ] V}

theorem first (m : s.RestrictsToBimodule br) (a) (k : U) :
    s.action (R.fst.forms True a) k = br.left a k :=
  m.left a k

theorem second (m : s.RestrictsToBimodule br) {i a} (ha : a ∈ (R.formGrading True).component i)
    (k : U) :
    s.action (R.snd.forms True a) k =
      br.right (scale D.toGrading (signElement i) k) a :=
  m.right ha k

theorem carries_iff (m : s.RestrictsToBimodule br) (t : DgAction F E)
    (hl : Graded.PreservesDegree D.toGrading E.toGrading l)
    (f : (R.prod R).Form True →ₐ[ℂ] A)
    (lact : R.Form True → V → V) (ract : V → (R.Form True →ₗ[ℂ] V))
    (left : ∀ a v, t.action (f (R.fst.forms True a)) v = lact a v)
    (right : ∀ {i a}, a ∈ (R.formGrading True).component i → ∀ v,
      t.action (f (R.snd.forms True a)) v = ract (scale E.toGrading (signElement i) v) a) :
    s.Carries t f l ↔
      (∀ a u, l (br.left a u) = lact a (l u)) ∧
      (∀ u a, l (br.right u a) = ract (l u) a) := by
  constructor
  · intro h
    constructor
    · intro a u; rw [← m.first, h, left]
    · intro u a
      induction a using (R.formGrading True).induction with
      | A => simp [*]
      | H i a ha =>
        have e := h (R.snd.forms True a) (scale D.toGrading (signElement i) u)
        rwa [m.second ha, scale_signElement_signElement_apply, right ha, hl.scale,
            scale_signElement_signElement_apply] at e
  · rintro ⟨le, ri⟩ a
    induction a using R.square_induction with
    | zero => intro; simp
    | add => intro; simp [*]
    | mul => intro; simp [s.mul,t.mul, *]
    | first => intro; rw [m.first,le,left]
    | second _ _ ha => intro; rw [m.second ha,ri,right ha,hl.scale]

variable {t : DgAction ((R'.prod R').form True) E} {br' : BimoduleActions (R'.form True) E}

theorem carries_pair_iff (m : s.RestrictsToBimodule br) (m' : t.RestrictsToBimodule br')
    (hl : Graded.PreservesDegree D.toGrading E.toGrading l)
    (f : (R.prod R).Form True →ₐ[ℂ] (R'.prod R').Form True)
    (f₁ : R.Form True →ₐ[ℂ] R'.Form True)
    (f₂ : R.Form True →ₐ[ℂ] R'.Form True)
    (first : ∀ a, f (R.fst.forms True a) = R'.fst.forms True (f₁ a))
    (second : ∀ a, f (R.snd.forms True a) = R'.snd.forms True (f₂ a))
    (hf₂ : IsDGMap (R.form True) (R'.form True) f₂) :
    s.Carries t f l ↔ br.Tracks br' f₁ f₂ l := by
  refine (m.carries_iff t hl f (fun a v => br'.left (f₁ a) v)
    (fun v => br'.right v ∘ₗ f₂.toLinearMap) ?_ ?_).trans
      ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.left, h.right⟩⟩
  · intro a v; rw [first,m'.first]
  · intro i a ha v
    rw [second]
    exact m'.second (hf₂.graded ha) v

theorem carries_dilationHom_iff (m : s.RestrictsToBimodule br) (m' : t.RestrictsToBimodule br')
    (hl : Graded.PreservesDegree D.toGrading E.toGrading l)
    (f : DilationHom (R'.prod R') (R.prod R)) (f₁ f₂ : DilationHom R' R)
    (first : R.fst.comp f = f₁.comp R'.fst)
    (second : R.snd.comp f = f₂.comp R'.snd) :
    s.Carries t (f.forms True) l ↔ br.Tracks br' (f₁.forms True) (f₂.forms True) l :=
  m.carries_pair_iff m' hl _ _ _
    (DilationHom.squared first True) (DilationHom.squared second True) (f₂.dforms True)

theorem carries_id_iff (m : s.RestrictsToBimodule br)
    {t : DgAction ((R.prod R).form True) E} {br' : BimoduleActions (R.form True) E}
    (m' : t.RestrictsToBimodule br')
    (hl : Graded.PreservesDegree D.toGrading E.toGrading l) :
    s.Carries t id l ↔ br.Tracks br' id id l :=
  m.carries_pair_iff m' hl (.id ..) (.id ..) (.id ..)
    (fun _ => rfl) (fun _ => rfl) (.id _)

theorem carries_reductiveAction_iff (m : s.RestrictsToBimodule br) (J : ReductiveAction R O)
    (g : G × G)
    {l : U →ₗ[ℂ] U}
    (hl : Graded.PreservesDegree D.toGrading D.toGrading l) :
    s.Carries s ((J.prod J).forms True g) l ↔
      br.Tracks br (J.forms True g.1) (J.forms True g.2) l :=
  m.carries_dilationHom_iff m hl ((J.prod J).inverseAction g) (J.inverseAction g.1)
    (J.inverseAction g.2)
    (DilationHom.ext fun _ => rfl) (DilationHom.ext fun _ => rfl)

end RestrictsToBimodule

def viaMul (F : DGAlgebra ℂ A) : DgAction F F.toComplex where
  action := LinearMap.mul ℂ A
  chainPairing := pair_mul F
  one k := one_mul k
  mul := mul_assoc

theorem viaMul_action (F : DGAlgebra ℂ A) (a b : A) :
    (viaMul F).action a b = a*b := rfl

theorem RestrictsToBimodule.carries_diagonalHom_iff {s : DgAction ((R.prod R).form True) D}
    {br : BimoduleActions (R.form True) D} (m : s.RestrictsToBimodule br)
    {e : U →ₗ[ℂ] R.Form True} (he : Graded.PreservesDegree D.toGrading (R.formGrading True) e) :
    s.Carries (viaMul (R.form True)) (R.diagonalHom.forms True) e ↔
      (∀ a u, e (br.left a u) = a * e u) ∧
      (∀ u a, e (br.right u a) = e u * a) := by
  refine m.carries_iff (viaMul (R.form True)) he (R.diagonalHom.forms True)
    (·*·) (fun v => LinearMap.mul ℂ _ v) ?_ ?_
  · intro a v
    rw [← DilationHom.forms_comp, DilationGroup.lowSide_diagonalHom, DilationHom.forms_id,
        viaMul_action]
  · intro i a ha v
    rw [← DilationHom.forms_comp, DilationGroup.highSide_diagonalHom, DilationHom.forms_id,
        viaMul_action]
    exact (R.g_super True trivial).mul_eq_sign_swap ha v

end DgAction

open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y z a b : J}

open EntryTest
variable {L : SlotSystem J} {B : SemidirectProduct S R O}

theorem DgAction.RestrictsToBimodule.carries_act_iff
    {s : DgAction ((L.dilationGroup2 R x).form True) D}
    {br : BimoduleActions ((L.dilationGroup R x).form True) D}
    (m : s.RestrictsToBimodule br) (B : SemidirectProduct S R O) (g)
    {l : U →ₗ[ℂ] U}
    (hl : Graded.PreservesDegree D.toGrading D.toGrading l) :
    s.Carries s ((L.split2 B x).reductiveAction.forms True g) l ↔
      br.Tracks br ((L.exteriorAction B).act x g.1) ((L.exteriorAction B).act x g.2) l :=
  m.carries_reductiveAction_iff (L.reductiveAction B.reductiveAction x) g hl

namespace KernelSystem
variable (K : KernelSystem (L.exteriorAction B))

theorem carries_act {d} {s : DgAction ((L.dilationGroup2 R x).form True) (K.obj x d).cx}
    (m : s.RestrictsToBimodule (K.bimoduleActions x d)) (g) :
    s.Carries s ((L.split2 B x).reductiveAction.forms True g) (K.act x d g) :=
  (m.carries_act_iff B g (K.equivariantComplex x d g).grade).mpr (K.bimoduleActions_act x d g)

theorem carries_eval
    {s : DgAction ((L.dilationGroup2 R x).form True) (K.obj x false).cx}
    (m : s.RestrictsToBimodule (K.bimoduleActions x false)) :
    s.Carries (DgAction.viaMul ((L.dilationGroup R x).form True))
      ((L.dilationGroup R x).diagonalHom.forms True)
      (chainMap (K.eval x)) :=
  (m.carries_diagonalHom_iff (chainCompatible_map (K.eval x)).grade).mpr
    ⟨K.left_eval x, K.right_eval x⟩

theorem eval_actOn
    {s : DgAction ((L.dilationGroup2 R x).form True) (K.obj x false).cx}
    (m : s.RestrictsToBimodule (K.bimoduleActions x false))
    (u : (L.dilationGroup2 R x).Form True) (t : K.obj x false) :
    chainMap (K.eval x) (s.action u t) =
      (L.dilationGroup R x).diagonalHom.forms True u *
        (show (L.dilationGroup R x).Form True from chainMap (K.eval x) t) :=
  K.carries_eval m u t

end KernelSystem
end

namespace DgAction
open OAI.Algebra.BigradedComplex Algebraic GradedTensor

set_option backward.isDefEq.respectTransparency false

variable {U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module ℂ U] [Module ℂ V]
    {D : Complex ℂ U} {E : Complex ℂ V}

variable {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {F : DGAlgebra ℂ A} {T : DGAlgebra ℂ B}
    (s : DgAction F D) (t : DgAction T E)

theorem scale_action_both (z : GradingTorus) (a : A) (u : U) :
    scale D.toGrading z (s.action a u) =
      s.action (scale F.toGrading z a) (scale D.toGrading z u) :=
  graded₂_iff.mp s.chainPairing.grade z a u

/-! ## Tensor product of modules -/

private abbrev tensorAction : GradedTensor (underlyingGrading F) (underlyingGrading T) →ₗ[ℂ]
    U ⊗[ℂ] V →ₗ[ℂ] U ⊗[ℂ] V :=
  tensorPair T.toGrading D.toGrading s.action t.action

private theorem tensorAction_on {i} {b : B} (hb : b ∈ (underlyingGrading T).component i)
    (a : A) (u : U) (v : V) :
    tensorAction s t (tmul _ _ a b) (u ⊗ₜ[ℂ] v) =
      s.action a (scale D.toGrading (signElement i) u) ⊗ₜ[ℂ] t.action b v :=
  tensor_left (L := T.toGrading) (M := D.toGrading) s.action t.action hb a u v

private theorem tensorAction_one (w) : tensorAction s t 1 w = w := by
  induction w with
  | add => simp [*]
  | tmul =>
    rw [← tmul_one, tensorAction_on _ _ (underlyingGrading T).unit,
      signElement_zero, RationalRep.one, s.one, t.one]

private theorem tensorAction_mul (x y : GradedTensor (underlyingGrading F) (underlyingGrading T))
    (w) :
    tensorAction s t (x*y) w = tensorAction s t x (tensorAction s t y w) := by
  induction x using induction_right with
  | zero => simp
  | add => simp [add_mul, *]
  | on i a b hb =>
    induction y using induction_right with
    | zero => simp
    | add => simp [mul_add, *]
    | on j a' b' hb' =>
      induction w with
      | add => simp [*]
      | tmul =>
        rw [tmul_mul hb, tensorAction_on _ _ ((underlyingGrading T).mul hb hb'),
          tensorAction_on _ _ hb', tensorAction_on _ _ hb,
          signElement_add, RationalRep.mul, s.scale_action_both, s.mul, t.mul]; rfl

/-- External tensor product, with Koszul sign via `tensorPair`. -/
def tensor : DgAction (GradedTensor.dg F T) (tensorCx D E) where
  action := tensorAction s t
  chainPairing := s.chainPairing.tensorPair t.chainPairing
  one := tensorAction_one s t
  mul := tensorAction_mul s t

theorem tensor_action_tmul {i} {b : B} (hb : b ∈ (underlyingGrading T).component i)
    (a : A) (u : U) (v : V) :
    (s.tensor t).action (tmul _ _ a b) (u ⊗ₜ[ℂ] v) =
      s.action a (scale D.toGrading (signElement i) u) ⊗ₜ[ℂ] t.action b v :=
  tensorAction_on s t hb a u v

end DgAction

end

end OAI.RepresentationTheory.Graded
