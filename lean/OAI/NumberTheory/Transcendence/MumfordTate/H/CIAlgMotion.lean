module

import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgFamilySpec
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgLiftAction
import OAI.NumberTheory.Transcendence.MumfordTate.H.CILift
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Orbit motions; finite order of normalized stabilizers

The joint action by graded mixers and variable changes gives polynomial
motions whose tangent image contains W.

For a system with computed cohomology and scalar Lie stabilizer, each stabilizer which has
been normalized to fix a nonzero vector has finite order. This is
proved by an explicit Zariski-open neighborhood of the identity: the
system of equations necessary for a lift fixing the vector
has injective derivative,
so we can write the differences as multiplication by a matrix of full
rank; then use Noetherianity along powers.
-/

noncomputable section

open MvPolynomial
open scoped Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Movement

variable {ι : Type} [Fintype ι]

local notation "V" => (ι → ℂ)

omit [Fintype ι] in
def Pol (f : V → ℂ) : Prop := ∃ p : MvPolynomial ι ℂ, ∀ x, eval x p = f x

def Jet (f u : V → ℂ) : Prop :=
  ∃ q : ι → MvPolynomial ι ℂ,
    (∀ x, f x = f 0 + ∑ i, x i * eval x (q i)) ∧
    (∀ x, u x = ∑ i, x i * eval 0 (q i))

namespace Jet

variable {f g u v : (ι → ℂ) → ℂ}

lemma congr' (hf : Jet f u) (he : ∀ x, v x = u x) : Jet f v := funext he ▸ hf

lemma const (c : ℂ) : Jet (fun _ : V => c) (fun _ => 0) :=
  ⟨fun _ => 0, by simp, by simp⟩

lemma add (hf : Jet f u) (hg : Jet g v) :
    Jet (fun x => f x + g x) (fun x => u x + v x) := by
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  refine ⟨fun i => p i + q i, fun x => ?_, fun x => ?_⟩
  all_goals dsimp only
  · rw [hp x, hq x]
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  · rw [hp', hq']
    simp [mul_add, Finset.sum_add_distrib]

lemma pol (hf : Jet f u) : Pol f := by
  obtain ⟨q,h,_⟩ := hf
  exact ⟨C (f 0) + ∑ i, X i * q i, fun x => by rw [h x]; simp⟩

lemma mul (hf : Jet f u) (hg : Jet g v) :
    Jet (fun x => f x * g x) (fun x => u x * g 0 + f 0 * v x) := by
  obtain ⟨a,ha⟩ := hf.pol
  obtain ⟨p,hp,hp'⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  refine ⟨fun i => p i * C (g 0) + q i * a, fun x => ?_, fun x => ?_⟩
  all_goals simp only [map_add, map_mul, eval_C, ha, mul_add, ← mul_assoc,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  · rw [hp x, hq x]
    ring
  · rw [hp', hq']
    ring

lemma smul (hf : Jet f u) (c : ℂ) : Jet (fun x => c * f x) (fun x => c * u x) :=
  ((const c).mul hf).congr' (by simp)

lemma linear (a : V →ₗ[ℂ] ℂ) : Jet a a := by
  refine ⟨fun i => C (a (Pi.basisFun ℂ ι i)), fun x => ?_, fun x => ?_⟩
  all_goals simpa [-Module.Basis.sum_repr] using
    congrArg a ((Pi.basisFun ℂ ι).sum_repr x).symm

lemma sum {α : Type} (s : Finset α) (f u : α → V → ℂ)
    (h : ∀ i ∈ s, Jet (f i) (u i)) :
    Jet (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι := ι) 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih (fun i hi =>
      h i (Finset.mem_insert_of_mem hi)))

lemma diff_eval (p : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun x => eval x p) 0 := by
  induction p using MvPolynomial.induction_on with
  | C => simp
  | add p q hp hq =>
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [map_mul, eval_X]
    exact hp.mul ((ContinuousLinearMap.proj i : V →L[ℂ] ℂ).differentiableAt)

lemma diff (h : Jet f u) : DifferentiableAt ℂ f 0 :=
  let ⟨p,e⟩ := h.pol
  (funext e) ▸ diff_eval p

lemma deriv (h : Jet f u) (x) : fderiv ℂ f 0 x = u x := by
  obtain ⟨p,e,e'⟩ := h
  let l (i : ι) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i
  rw [show f = fun y => f 0 + ∑ i, l i y * eval y (p i) from funext e,
    e', fderiv_const_add, fderiv_fun_sum (A := fun i y => l i y * eval y (p i)) (fun i _ =>
      (l i).differentiableAt.mul (diff_eval _)), sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fderiv_fun_mul (l i).differentiableAt (diff_eval _), (l i).fderiv]
  simp [l, mul_comm]

end Jet

lemma deriv_vector {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (f u : V → E)
    (h : ∀ a : E →ₗ[ℂ] ℂ, Jet (a ∘ f) (a ∘ u)) (x) :
    fderiv ℂ f 0 x = u x := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let l i : E →L[ℂ] ℂ := (ContinuousLinearMap.proj i).comp e.toContinuousLinearMap
  have hf : DifferentiableAt ℂ f 0 :=
    e.comp_differentiableAt_iff.mp (differentiableAt_pi.mpr fun i => (h (l i).toLinearMap).diff)
  apply e.injective
  funext i
  have d : fderiv ℂ (l i ∘ f) 0 x = l i (u x) := (h (l i).toLinearMap).deriv x
  rw [fderiv_comp _ (l i).differentiableAt hf, (l i).fderiv] at d
  exact d

variable {P : Format}

def probe (i : P.I) (x : P.J → ℂ) : Eqns P ℂ →ₗ[ℂ] ℂ where
  toFun f := eval x (f i)
  map_add' f g := map_add _ _ _
  map_smul' c f := by simp [smul_eq_C_mul]

lemma jet_eqns (f u : V → Eqns P ℂ)
    (h : ∀ i x, Jet (fun t => eval x (f t i)) (fun t => eval x (u t i)))
    (a : Eqns P ℂ →ₗ[ℂ] ℂ) :
    Jet (a ∘ f) (a ∘ u) := by
  let W : Submodule ℂ (Module.Dual ℂ (Eqns P ℂ)) :=
    { carrier := {a | Jet (a ∘ f) (a ∘ u)}
      zero_mem' := Jet.const 0
      add_mem' := Jet.add
      smul_mem' := fun c _ h => Jet.smul h c }
  have hbot : W.dualCoannihilator = ⊥ := by
    refine eq_bot_iff.mpr fun b hb => (Submodule.mem_bot _).mpr (Eqns.ext fun i => ?_)
    rw [Eqns.zero_apply]
    exact MvPolynomial.funext fun x => (map_zero (eval x)).symm ▸
      ((Submodule.mem_dualCoannihilator b).mp hb (probe i x) (h i x))
  change a ∈ W
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hbot, Submodule.dualAnnihilator_bot]
  trivial

lemma jet_var (B : V →ₗ[ℂ] Matrix P.J P.J ℂ) (p : MvPolynomial P.J ℂ) (x : P.J → ℂ) :
    Jet (fun t => eval x (subVar (1 + B t) p)) (fun t => eval x (vel (B t) p)) := by
  have hx (j) :
      Jet (fun t => eval x (subVar (1 + B t) (X j))) (fun t => eval x (vel (B t) (X j))) := by
    simp only [vel_X, subVar_X, mulX_add, mulX_one, Pi.add_apply, map_add, eval_X]
    let a : V →ₗ[ℂ] ℂ :=
      { toFun t := eval x (mulX (B t) j)
        map_add' := by simp [mulX_add]
        map_smul' := by simp [mulX_smul, smul_eq_C_mul] }
    exact Jet.congr' ((Jet.const (x j)).add (Jet.linear a))
      (fun t => (zero_add (a t)).symm)
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [subVar_C, eval_C, show ∀ D : Matrix P.J P.J ℂ, vel D (C c) = 0 from
      fun D => (vel D).map_algebraMap _, map_zero]
    exact .const _
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp_rw [map_mul, Derivation.leibniz]
    refine (hp.mul (hx j)).congr' ?_
    intro t
    simp [subVar_one]; ring

def mixerProbe (x : P.J → ℂ) (i j : P.I) : mixers P ℂ →ₗ[ℂ] ℂ where
  toFun A := eval x (A.val i j)
  map_add' _ _ := map_add _ _ _
  map_smul' c A := by
    change eval x (c • A.val i j) = _
    simp [smul_eq_C_mul]

lemma jet_motion (f : Eqns P ℂ)
    (A : V →ₗ[ℂ] mixers P ℂ) (B : V →ₗ[ℂ] Matrix P.J P.J ℂ)
    (a : Eqns P ℂ →ₗ[ℂ] ℂ) :
    Jet (fun t => a (mix (1+A t) (changeVar P (1+B t) f)))
      (fun t => a (f.jacAct (B t) + mix (A t) f)) := by
  refine jet_eqns (fun t => mix (1+A t) (changeVar P (1+B t) f))
    (fun t => f.jacAct (B t) + mix (A t) f) ?_ a
  intro i x
  simp only [map_add, LinearMap.add_apply, mix_one, Eqns.add_apply, mix_apply,
    changeVar_apply, Eqns.jacAct_vel, map_sum, map_mul]
  refine (jet_var B _ _).add (Jet.sum _ (fun j t =>
    eval x ((A t).val i j) * eval x (subVar (1+B t) (f j)))
    (fun j t => eval x ((A t).val i j) * eval x (f j)) ?_)
  intro j _
  refine ((Jet.linear ((mixerProbe x i j).comp A)).mul (jet_var B (f j) x)).congr' ?_
  intro t
  simp [subVar_one]
  exact Or.inl rfl

omit [Fintype ι] in
lemma pol_det {n : Type} [Fintype n] [DecidableEq n] (M : V → Matrix n n ℂ)
    (h : ∀ i j, Pol (fun t => M t i j)) : Pol (fun t => (M t).det) := by
  choose p hp using h
  refine ⟨(Matrix.of p).det, fun t => ?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => hp i j t)

lemma motion_open (A : V →ₗ[ℂ] mixers P ℂ) (B : V →ₗ[ℂ] Matrix P.J P.J ℂ) :
    ∃ p : MvPolynomial ι ℂ, eval 0 p ≠ 0 ∧ ∀ t, eval t p ≠ 0 →
      IsUnit (1 + A t) ∧ IsUnit (1 + B t) := by
  let M (t) := (1 + A t).val.map (eval 0)
  have hm : M 0 = 1 := by
    simp only [M, map_zero, add_zero]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨p,hp⟩ := pol_det M (fun i j => by
    let a := mixerProbe 0 i j
    change Pol (fun t => a (1 + A t))
    simp_rw [map_add]
    exact ((Jet.const (a 1)).add (Jet.linear (a.comp A))).pol)
  obtain ⟨q,hq⟩ := pol_det (fun t => 1 + B t) (fun i j => by
    let b : V →ₗ[ℂ] ℂ :=
      { toFun := fun t => B t i j
        map_add' := by simp
        map_smul' := by simp }
    exact ((Jet.const ((1 : Matrix P.J P.J ℂ) i j)).add (Jet.linear b)).pol)
  refine ⟨p*q, by rw [map_mul,hp,hq]; simp [hm], fun t ht => ?_⟩
  rw [map_mul, hp, hq, mul_ne_zero_iff] at ht
  refine ⟨unit_mix (fun h => ht.1 ?_), (Matrix.isUnit_iff_isUnit_det _).mpr ht.2.isUnit⟩
  exact ((eval 0).map_det (1 + A t).val).symm.trans (by rw [h, map_zero])

public theorem motions (P : Format) :
    VHS.Motions {f : Eqns P ℂ | f.Good} Eqns.ProjEquiv Eqns.W := by
  intro f hf
  let e := (Module.finBasis ℂ (mixers P ℂ × Matrix P.J P.J ℂ)).equivFun.symm
  let A := LinearMap.fst .. |>.comp e.toLinearMap
  let B := LinearMap.snd .. |>.comp e.toLinearMap
  obtain ⟨p,h0,hp⟩ := motion_open A B
  refine ⟨_, inferInstance, p, 0, fun t => mix (1+A t) (changeVar P (1+B t) f),
    fun l => (jet_motion f A B l).pol, by simp [changeVar_one, mix_one], h0, ?_, ?_⟩
  · intro t ht
    obtain ⟨hA,g,hg⟩ := hp t ht
    dsimp only
    rw [← hg]
    have h := (Eqns.lift_mix _ hA).trans (f.lift_changeVar g)
    exact ⟨h.good_iff.mpr hf,h.symm.projEquiv⟩
  · intro δ h
    obtain ⟨D,hD⟩ := (f.mem_W.mp h)
    obtain ⟨C,hC⟩ := exists_mix f (δ - f.jacAct D) hD
    obtain ⟨t, ht⟩ := e.surjective (C,D)
    have hAt : A t = C := congrArg Prod.fst ht
    have hBt : B t = D := congrArg Prod.snd ht
    exact ⟨t, (deriv_vector (fun t => f.jacAct (B t) + mix (A t) f)
      (f := fun t => mix (1+A t) (changeVar P (1+B t) f))
      (jet_motion f A B) t).trans (by rw [hBt,hAt,hC,add_sub_cancel])⟩

/-! Zariski isolation. -/

lemma pol_affine (p : MvPolynomial ι ℂ) (T : V →ₗ[ℂ] V) (b : V) :
    Pol (fun x => eval (b + T x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c,by simp⟩
  | add p q hp hq =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q',hq'⟩ := hq
    exact ⟨p'+q',by simp [hp',hq']⟩
  | mul_X p i hp =>
    obtain ⟨p',hp'⟩ := hp
    obtain ⟨q,hq⟩ : Pol (fun x => (b + T x) i) :=
      ((Jet.const (b i)).add (Jet.linear ((LinearMap.proj i).comp T))).pol
    exact ⟨p'*q,by simp [hp',hq]⟩

lemma recurrence (x : ℕ → V)
    (h : ∀ n, ∃ b : V, ∃ T : V →ₗ[ℂ] V, ∀ k, b + T (x (n+k)) = x k)
    (p : MvPolynomial ι ℂ) (h0 : eval (x 0) p ≠ 0) :
    ∃ n > 0, eval (x n) p ≠ 0 := by
  choose q hq using show ∀ n, ∃ q, ∀ k, eval (x (n+k)) q = eval (x k) p from by
    intro n
    obtain ⟨b,T,hT⟩ := h n
    obtain ⟨q,hq⟩ := pol_affine p T b
    exact ⟨q,by simp [hq,hT]⟩

  let I (n : ℕ) := Ideal.span (q '' Set.Iio n)
  obtain ⟨n,hn⟩ : ∃ n, ¬ I n < I (n+1) := by
    by_contra! h
    exact not_strictMono_of_wellFoundedGT I (strictMono_nat_of_lt_succ h)
  have hle : I (n+1) ≤ I n := by
    by_contra hn'
    exact hn (lt_of_le_not_ge (Ideal.span_mono (Set.image_mono
      (Set.Iio_subset_Iio (Nat.le_succ _)))) hn')
  by_contra! bad
  have : I n ≤ RingHom.ker (eval (x n)) := Ideal.span_le.mpr (by
    rintro _ ⟨m,hm,rfl⟩
    change m < n at hm
    exact (show eval (x n) (q m) = 0 from
      (show m + (n-m) = n by omega) ▸ (hq m (n-m)).trans (bad _ (by omega))))
  exact h0 ((hq n 0).symm.trans (this (hle
    (Ideal.subset_span ⟨n,Nat.lt_succ_self _,rfl⟩))))

lemma isolation {E : Type} [AddCommGroup E] [Module ℂ E]
    (q : V → E) (d : V →ₗ[ℂ] E) (hi : Function.Injective d)
    (h : ∀ a : E →ₗ[ℂ] ℂ, Jet (a ∘ q) (a ∘ d)) :
    ∃ p : MvPolynomial ι ℂ, eval 0 p ≠ 0 ∧ ∀ x, eval x p ≠ 0 → q x = q 0 → x = 0 := by
  classical
  obtain ⟨b,hb⟩ := d.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  choose r hr e using fun i => h ((LinearMap.proj i).comp b)
  let M (x) := Matrix.of fun i j => eval x (r i j)
  obtain ⟨p,hp⟩ := pol_det M (fun i j => ⟨r i j,fun _ => rfl⟩)
  have mul (x y i) : (M x *ᵥ y) i = ∑ j, y j * eval x (r i j) :=
    Finset.sum_congr rfl fun _ _ => mul_comm ..
  have id : M 0 = 1 := by
    rw [Matrix.ext_iff_mulVec]
    intro x
    rw [Matrix.one_mulVec]
    funext i
    rw [mul, ← e]
    exact congrFun (DFunLike.congr_fun hb x) i
  refine ⟨p,by rw [hp]; simp [id], fun x hx hx' => ?_⟩
  rw [hp] at hx
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hx.isUnit)
  rw [Matrix.mulVec_zero]
  funext i
  have := hr i x
  simp only [Function.comp_apply, hx', left_eq_add] at this
  rw [mul,this]
  rfl

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Movement

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns

variable {P : Format} (f : Eqns P ℂ)

@[expose] public def bad : Submodule ℂ (Eqns P ℂ) where
  carrier := {δ | ∀ i, δ i ∈ f.ideal}
  add_mem' h k i := f.ideal.add_mem (h i) (k i)
  zero_mem' _ := f.ideal.zero_mem
  smul_mem' c _ h i := by
    rw [smul_apply, smul_eq_C_mul]
    exact f.ideal.mul_mem_left _ (h i)

namespace Isolated

open Movement

lemma exists_iso {ι : Type} [Fintype ι]
    (B : (ι → ℂ) ≃ₗ[ℂ] Matrix P.J P.J ℂ)
    (hl : f.LieScalar) (v : P.J → ℂ) (hv : v ≠ 0) :
    ∃ p, eval (0 : ι → ℂ) p ≠ 0 ∧ ∀ x, eval x p ≠ 0 →
      (1 + B x) *ᵥ v = v → changeVar P (1 + B x) f ∈ f.bad → x = 0 := by
  let V := ι → ℂ
  let Q := f.bad.mkQ
  let L : V →ₗ[ℂ] (P.J → ℂ) :=
    { toFun := fun x => B x *ᵥ v
      map_add' := by simp [Matrix.add_mulVec]
      map_smul' := by simp [Matrix.smul_mulVec] }
  let q (x : V) := (Q (changeVar P (1 + B x) f), L x)
  let d := (Q.comp (f.jacAct.comp B.toLinearMap)).prod L
  have hz (w) : Q w = 0 ↔ w ∈ f.bad := Submodule.Quotient.mk_eq_zero _
  have hi : Function.Injective d := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h : B x *ᵥ v = 0 := congrArg Prod.snd hx
    obtain ⟨a,e⟩ := hl (B x) ((hz _).mp (congrArg Prod.fst hx))
    rw [e, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    rw [← B.injective.eq_iff, e, (smul_eq_zero.mp h).resolve_right hv, zero_smul, map_zero]
  obtain ⟨p,hp,h⟩ := isolation q d hi (by
    intro a
    have h₁ := jet_eqns (fun t => changeVar P (1 + B t) f) (fun t => f.jacAct (B t))
      (fun i x => by
        simp only [changeVar_apply, jacAct_vel]; exact jet_var B.toLinearMap (f i) x)
      (a.comp ((LinearMap.inl ..).comp Q))
    have h₂ := Jet.linear (a.comp ((LinearMap.inr ..).comp L))
    change Jet (fun x => a (Q (changeVar P (1 + B x) f), L x))
      (fun x => a (Q (f.jacAct (B x)), L x))
    simpa only [Function.comp_apply, Function.comp_def, LinearMap.comp_apply,
      LinearMap.inl_apply, LinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
      add_zero, zero_add] using h₁.add h₂)
  refine ⟨p,hp,fun x hx e hb => h x hx (Prod.ext ?_ ?_)⟩
  · simpa only [q, (hz _).mpr hb, map_zero, add_zero, changeVar_one] using
      ((hz f).mpr (fun i => Ideal.subset_span (Set.mem_range_self i))).symm
  · rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_left] at e
    exact e.trans (map_zero L).symm

lemma finite_power (hf : f.Cohom) (hl : f.LieScalar)
    {g : GL P.J ℂ} (hg : f.Lift f g) {v} (hv : v ≠ 0) (e : g.val *ᵥ v = v) :
    ∃ n : ℕ, 0 < n ∧ g.val ^ n = 1 := by
  let B := (Module.finBasis ℂ (Matrix P.J P.J ℂ)).equivFun.symm
  obtain ⟨p,hp,h⟩ := exists_iso f B hl v hv
  let x (n : ℕ) := B.symm ((g^n).val - 1)
  obtain ⟨n,hn,hx⟩ := recurrence x (by
    intro m
    let A := ((g^m)⁻¹).val
    refine ⟨B.symm (A - 1), B.symm.toLinearMap.comp
      ((LinearMap.mulLeft ℂ A).comp B.toLinearMap), fun k => ?_⟩
    change _ + B.symm (A * B (B.symm _)) = _
    rw [B.apply_symm_apply, ← map_add, mul_sub, pow_add, Units.val_mul, ← mul_assoc,
      Units.inv_mul, one_mul, mul_one]
    exact congrArg B.symm (by abel)) p (by
      rw [show x 0 = 0 by simp [x]]
      exact hp)
  have lift (k : ℕ) : f.Lift f (g^k) := by
    induction k with
    | zero => simpa using Lift.refl f
    | succ k ih => rw [pow_succ]; exact hg.trans ih
  have vec (k : ℕ) : (g^k).val *ᵥ v = v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Units.val_mul, ← Matrix.mulVec_mulVec, e, ih]
  have ex : 1 + B (x n) = (g^n).val := by unfold x; rw [B.apply_symm_apply, add_sub_cancel]
  have t := h (x n) hx
  rw [ex] at t
  have := t (vec n) (fun i => (lift n).membership hf i)
  exact ⟨n,hn,by rw [← Units.val_pow_eq_pow_val, ← ex, this, map_zero, add_zero]⟩

end Isolated

open Matrix

public theorem diagonalizable (hf : f.Cohom) (hl : f.LieScalar)
    {g : GL P.J ℂ} (hg : f.Lift f g) :
    ∃ (B : GL P.J ℂ) (d : P.J → ℂ),
      (B⁻¹ * g * B).val = diagonal d := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue g.val.toLin'
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have vt : g.val *ᵥ v = c • v := hv.apply_eq_smul
  have hc0 : c ≠ 0 := by
    intro h
    apply hv.2
    apply mulVec_injective_of_isUnit g.isUnit
    rw [vt, h, zero_smul, mulVec_zero]
  let g' : GL P.J ℂ :=
    ⟨c⁻¹ • g.val, c • g⁻¹.val,
      by rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hc0, Units.mul_inv],
      by rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hc0, Units.inv_mul]⟩
  obtain ⟨n,hn,hp⟩ := Isolated.finite_power f hf hl (g := g')
    (hg.of_scalar (Units.mk0 _ hc0)⁻¹ rfl) hv.2
    (by change (c⁻¹ • g.val) *ᵥ v = _; rw [smul_mulVec, vt, inv_smul_smul₀ hc0])
  obtain ⟨B,d,e⟩ := (Groups.IsSS.of_pow (by exact_mod_cast hn.ne') hp).exists_diagonal
  refine ⟨B,c • d,?_⟩
  have gval : g.val = c • g'.val := (smul_inv_smul₀ hc0 _).symm
  rw [Units.val_mul, Units.val_mul, gval, mul_smul_comm, smul_mul_assoc, e,
    mul_assoc, mul_assoc, Units.inv_mul, mul_one]
  rw [← mul_assoc, Units.inv_mul, one_mul, diagonal_smul]

end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Eqns
