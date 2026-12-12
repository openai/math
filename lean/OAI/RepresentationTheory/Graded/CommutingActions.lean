import OAI.RepresentationTheory.Graded.CobarDifferential
import OAI.RepresentationTheory.Graded.TensorProduct

/-!
Pullbacks of forms along commuting group maps and the induced bimodule actions.
-/

/-! Splitting forms along commuting group arrows. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {N M K H : Type} [Group N] [Group M] [Group K] [Group H]
    {R : DilationGroup N} {S : DilationGroup M} {T : DilationGroup K} {U : DilationGroup H}

/-- Map of rays. -/
structure DilationHom (R : DilationGroup N) (S : DilationGroup M) where
  groupHom : N →* M
  arrow : R.DilationMap S groupHom

namespace DilationHom

def id (R : DilationGroup N) : DilationHom R R := ⟨_, .id R⟩

def comp (a : DilationHom S T) (b : DilationHom R S) : DilationHom R T :=
  ⟨a.groupHom.comp b.groupHom, a.arrow.comp b.arrow⟩

theorem ext {a b : DilationHom R S} (e : ∀ x, a.groupHom x = b.groupHom x) : a = b := by
  cases a; cases b; congr
  exact MonoidHom.ext e

variable (a : DilationHom R S) (p : Prop)

abbrev pull : S.O →ₐ[ℂ] R.O := a.arrow.reg.pull

abbrev forms : S.Form p →ₐ[ℂ] R.Form p := a.arrow.formMap (fun x => x)

theorem dforms : IsDGMap (S.form p) (R.form p) (a.forms p) :=
  a.arrow.dmap _

theorem tau (f : S.O) :
    a.forms p (S.tau p f) = R.tau p (a.pull f) :=
  a.arrow.formMap_tau _ f

theorem forms_id (v : R.Form p) : (id R).forms p v = v :=
  DFunLike.congr_fun ((R.tau_gen p).ext (f' := .id ..)
    (fun _ => (id R).tau p _)) v

theorem forms_comp (b : DilationHom S T) (v : T.Form p) :
    (b.comp a).forms p v = a.forms p (b.forms p v) :=
  DFunLike.congr_fun ((T.tau_gen p).ext (f := (b.comp a).forms p)
    (f' := (a.forms p).comp (b.forms p))
    (fun _ => by rw [tau,AlgHom.comp_apply,tau,tau]; rfl)) v

end DilationHom

structure CommutingMaps (R : DilationGroup N) (S : DilationGroup M) (T : DilationGroup K) where
  l : DilationHom S R
  r : DilationHom T R
  commute (x : M) (y : K) : l.groupHom x * r.groupHom y = r.groupHom y * l.groupHom x

namespace CommutingMaps

variable (a : CommutingMaps R S T) {A : Type} [Ring A] [_root_.Algebra ℂ A] {D : DGAlgebra ℂ A}
    {L : S.O →ₗ[ℂ] A} {W : T.O →ₗ[ℂ] A}

def sum (L : S.O →ₗ[ℂ] A) (W : T.O →ₗ[ℂ] A) : R.O →ₗ[ℂ] A :=
  (L ∘ₗ a.l.pull.toLinearMap) + (W ∘ₗ a.r.pull.toLinearMap)

variable {ι : Type} [Fintype ι] {f : R.O} {c e : ι → R.O}

theorem mixed (h : CoproductExpansion f c e) :
    ∑ i, a.l.pull (c i) ⊗ₜ[ℂ] a.r.pull (e i) =
      ∑ i, a.l.pull (e i) ⊗ₜ[ℂ] a.r.pull (c i) := by
  refine evalTensor_ext fun x => ev_ext fun y => ?_
  simp only [DilationHom.pull, map_sum, evalTensor_tmul, ev_pull, map_smul, smul_eq_mul]
  rw [← h, ← a.commute, h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem mixed_mul (h : CoproductExpansion f c e)
    (skew : ∀ x y, L x * W y = -(W y * L x)) :
    ∑ i, L (a.l.pull (c i)) * W (a.r.pull (e i)) =
      -(∑ i, W (a.r.pull (c i)) * L (a.l.pull (e i))) := by
  let b := (LinearMap.mul ℂ A).compl₁₂ L W
  have u := congrArg (TensorProduct.lift b) (a.mixed h)
  simp only [map_sum, TensorProduct.lift.tmul] at u
  refine u.trans ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => skew ..

theorem twist (hl : S.TwistingCochain D L) (hr : T.TwistingCochain D W)
    (skew : ∀ x y, L x * W y = -(W y * L x)) :
    R.TwistingCochain D (a.sum L W) where
  shift _ _ hf := Submodule.add_mem _
    ((hl.intertwinesAlong a.l.arrow).shift hf) ((hr.intertwinesAlong a.r.arrow).shift hf)
  one := by simp [sum,hl.one,hr.one]
  d h := by
    simp only [sum, LinearMap.add_apply, map_add]
    rw [(hl.intertwinesAlong a.l.arrow).d h, (hr.intertwinesAlong a.r.arrow).d h]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, add_mul, mul_add,
      Finset.sum_add_distrib]
    rw [a.mixed_mul h skew]
    abel

theorem normal {p : Prop} (hl : S.Normalized p L) (hr : T.Normalized p W) :
    R.Normalized p (a.sum L W) where
  one := by simp [sum,hl.one,hr.one]
  mul hp x y := by
    simp [sum, hl.mul hp, hr.mul hp, DilationHom.pull, smul_add]
    abel

end CommutingMaps

namespace DilationGroup

abbrev formAlgebraGrading (R : DilationGroup N) (p : Prop) := underlyingGrading (R.form p)

theorem g_super (R : DilationGroup N) (p : Prop) (hp : p) :
    (R.formAlgebraGrading p).Supercommutative :=
  R.form_super p hp

open GradedTensor in
theorem tau_mixed (S : DilationGroup M) (T : DilationGroup K) (p : Prop) (x : S.O) (y : T.O) :
    left (S.formAlgebraGrading p) (T.formAlgebraGrading p) (S.tau p x) * right _ _ (T.tau p y) =
      -(right _ _ (T.tau p y) * left _ _ (S.tau p x)) := by
  refine SupportedIn.induction S.shifted_odd x (by simp) ?_ ?_
  · intro _ _ h k
    rw [map_add, map_add, add_mul, mul_add, h, k, neg_add]
  · intro i hi x hx
    have e : scale (T.formAlgebraGrading p).toGrading (signElement i) (T.tau p y) = -T.tau p y := by
      rw [hi]; exact T.tau_flip p y
    rw [(cross (S.formAlgebraGrading p) (T.formAlgebraGrading p)).mul_eq_sign_swap
        (S.tau_graded p hx), e, map_neg, neg_mul]

end DilationGroup

namespace CommutingMaps

variable (a : CommutingMaps R S T) (p : Prop)

open GradedTensor

def bimoduleActions : R.O →ₗ[ℂ] GradedTensor (S.formAlgebraGrading p) (T.formAlgebraGrading p) :=
  a.sum ((left _ _).toLinearMap ∘ₗ S.tau p) ((right _ _).toLinearMap ∘ₗ T.tau p)

theorem twist_bimoduleActions :
    R.TwistingCochain (dg (S.form p) (T.form p)) (a.bimoduleActions p) :=
  a.twist ((S.twistingCochain_tau p).post (left_dg ..)) ((T.twistingCochain_tau p).post
      (right_dg ..))
    (S.tau_mixed T p)

theorem normal_bimoduleActions : R.Normalized p (a.bimoduleActions p) :=
  a.normal ((S.normalized_tau p).post _) ((T.normalized_tau p).post _)

theorem sq_bimoduleActions (hp : p) (f : R.O) :
    a.bimoduleActions p f * a.bimoduleActions p f = 0 :=
  R.shifted_odd.sq (R := underlyingGrading (dg (S.form p) (T.form p)))
    (a.twist_bimoduleActions p).graded
    (by rw [underlyingGrading_dg]; exact isSuper (S.g_super p hp) (T.g_super p hp)) f

def split : R.Form p →ₐ[ℂ] GradedTensor (S.formAlgebraGrading p) (T.formAlgebraGrading p) :=
  R.formLift p _ (a.normal_bimoduleActions p) (a.sq_bimoduleActions p)

theorem split_tau (f : R.O) :
    a.split p (R.tau p f) =
      left _ _ (S.tau p (a.l.pull f)) + right _ _ (T.tau p (a.r.pull f)) :=
  R.formLift_tau p _ _ _ f

theorem dsplit : IsDGMap (R.form p) (dg (S.form p) (T.form p)) (a.split p) :=
  DilationGroup.dmap_formLift p (a.twist_bimoduleActions p) _ _

end CommutingMaps

end

end OAI.RepresentationTheory.Graded
