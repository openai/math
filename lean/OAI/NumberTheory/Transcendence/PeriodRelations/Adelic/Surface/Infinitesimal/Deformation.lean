module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.Jacobian
public import OAI.NumberTheory.Transcendence.Groups.Tangent.Vector
import OAI.NumberTheory.Transcendence.Groups.Affine.Coordinates
import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCriterion

/-!
# Deforming the Jacobian pairing
-/

noncomputable section
open Module Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
open MumfordTate.H.CI Groups

section linear

variable {Z : Type} [Preaffine Z]
variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

lemma post {f : Z → U →ₗ[ℂ] V} (hf : VRegular f) (g : V →ₗ[ℂ] W) :
    VRegular (fun z => g ∘ₗ f z) :=
  hf.map
    { toFun := fun u => g ∘ₗ u
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

lemma have_adj [FiniteDimensional ℂ V] (T : Z → End ℂ V) (rT : VRegular T)
    (x : Z) (h : T x = LinearMap.id) :
    ∃ (D : Z → ℂ) (A : Z → End ℂ V), Regular D ∧ VRegular A ∧
      D x = 1 ∧ A x = LinearMap.id ∧ ∀ z, A z ∘ₗ T z = D z • LinearMap.id := by
  let b := Module.finBasis ℂ V
  let M z := LinearMap.toMatrix b b (T z)
  have rM : Regular M := vRegular_matrix.mp (rT.map (LinearMap.toMatrix b b).toLinearMap)
  have e : M x = 1 := by simp [M, h]
  refine ⟨fun z => (M z).det, fun z => Matrix.toLin b b (M z).adjugate,
    rM.matrix_det, (vRegular_matrix.mpr rM.matrix_adjugate).map (Matrix.toLin b b).toLinearMap,
    by simp [e], by simp [e], fun z => ?_⟩
  have he : Matrix.toLin b b (M z) = T z := by simp [M]
  rw [← he, ← Matrix.toLin_mul, Matrix.adjugate_mul, map_smul, Matrix.toLin_one]

lemma have_left [FiniteDimensional ℂ U] {f : Z → U →ₗ[ℂ] V} (rf : VRegular f)
    (x : Z) (h : Injective (f x)) :
    ∃ (D : Z → ℂ) (L : Z → V →ₗ[ℂ] U), Regular D ∧ VRegular L ∧
      D x = 1 ∧ ∀ z, L z ∘ₗ f z = D z • LinearMap.id := by
  obtain ⟨l, hl⟩ := (f x).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  obtain ⟨D, A, rD, rA, hD, -, eq⟩ := have_adj _ (post rf l) x hl
  exact ⟨D, fun z => A z ∘ₗ l, rD, rA.map (LinearMap.lcomp ℂ U l), hD, eq⟩

/-- A basic open ensuring injectivity. -/
public lemma test_injective [FiniteDimensional ℂ U] {f : Z → U →ₗ[ℂ] V} (rf : VRegular f)
    (x : Z) (h : Injective (f x)) :
    ∃ D : Z → ℂ, Regular D ∧ D x ≠ 0 ∧ ∀ z, D z ≠ 0 → Injective (f z) := by
  obtain ⟨D, L, rD, -, hD, eq⟩ := have_left rf x h
  refine ⟨D, rD, by rw [hD]; exact one_ne_zero, fun z hz => ?_⟩
  apply Injective.of_comp (f := L z)
  change Injective (L z ∘ₗ f z)
  rw [eq]
  exact smul_right_injective _ hz

lemma deform_ann [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
    {f : Z → U →ₗ[ℂ] V} (rf : VRegular f)
    (x : Z) (h : Injective (f x)) (ψ : Dual ℂ V) (ha : ∀ u, ψ (f x u) = 0) :
    ∃ p : Z → Dual ℂ V, VRegular p ∧ p x = ψ ∧ ∀ z u, p z (f z u) = 0 := by
  obtain ⟨D, L, rD, rL, hD, eq⟩ := have_left rf x h
  refine ⟨fun z => D z • ψ - ψ ∘ₗ (f z ∘ₗ L z), ?_, ?_, ?_⟩
  · refine VRegular.sub (vRegular_const.smul rD) (post ?_ ψ)
    exact vRegular_linearMap.mpr fun v =>
      VRegular.apply (L := f) (f := fun z => L z v) (vRegular_linearMap.mp rf) (vRegular_linearMap.mp rL v)
  · simp only [hD, one_smul]
    ext; simp [ha]
  · intro z u
    have hh : L z (f z u) = D z • u := LinearMap.congr_fun (eq z) u
    simp [hh]

end linear

variable (n : Deg)

def catalectic :
    Dual ℂ (S (mid n)) →ₗ[ℂ] (S (n.d-2) →ₗ[ℂ] Dual ℂ (S (n.d-2))) where
  toFun ψ :=
    { toFun := fun a => ψ ∘ₗ times rfl a
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma catalectic_inj (ψ) : Injective (catalectic n ψ) ↔ RichFunctional n ψ := by
  rw [injective_iff_map_eq_zero]
  exact ⟨fun h a ha => h a (LinearMap.ext ha), fun h a ha => h a (LinearMap.congr_fun ha)⟩

public lemma rich_open {Z : Type} [Preaffine Z] {f : Z → Form n} (rf : VRegular f)
    (x : Z) (hx : Rich n (f x)) :
    ∃ D : Z → ℂ, Regular D ∧ D x ≠ 0 ∧ ∀ z, D z ≠ 0 → Rich n (f z) := by
  obtain ⟨d, rd, hd, dinj⟩ := test_injective (rf.map (jacobian n)) x hx.noSyz
  obtain ⟨ψ, hψ, rich⟩ := hx.exists_functional
  obtain ⟨p, rp, hp, ann⟩ := deform_ann (rf.map (jacobian n)) x hx.noSyz ψ
    ((mem_weights ..).mp hψ)
  obtain ⟨e, re, he, einj⟩ := test_injective (rp.map (catalectic n)) x
    ((catalectic_inj n (p x)).mpr (hp.symm ▸ rich))

  exact ⟨_, rd.mul re, mul_ne_zero hd he, fun z hz =>
    ⟨dinj z (left_ne_zero_of_mul hz), p z, (mem_weights ..).mpr (ann z),
      (catalectic_inj ..).mp (einj z (right_ne_zero_of_mul hz))⟩⟩

open MvPolynomial

-- Coefficient projection as in Geo/Theta/Descent.
lemma poly_project {ι : Type} (p : MvPolynomial ι ℂ) (l : Dual ℚ ℂ) :
    ∃ q : MvPolynomial ι ℚ, (∀ m, q.coeff m = l (p.coeff m)) ∧
      (∀ x : ι → ℚ, eval x q = l (eval (fun i => (x i : ℂ)) p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (l a), fun m => ?_, by simp⟩
    rw [coeff_C, coeff_C]
    split <;> simp
  | add a b ia ib =>
    obtain ⟨u, hu, hu'⟩ := ia
    obtain ⟨v, hv, hv'⟩ := ib
    exact ⟨u+v, by simp [hu,hv], by simp [hu',hv']⟩
  | mul_X a i ih =>
    obtain ⟨u, hu, hu'⟩ := ih
    refine ⟨u * X i, fun m => ?_, fun x => ?_⟩
    · rw [coeff_mul_X', coeff_mul_X']
      split <;> simp [hu]
    · rw [map_mul, eval_X, map_mul, eval_X, mul_comm, mul_comm _ (x i : ℂ), ← Rat.smul_def,
        map_smul, hu', smul_eq_mul]

lemma rational_open {ι : Type} {f : (ι → ℂ) → ℂ} (hf : Regular f)
    (x) (h : f x ≠ 0) :
    ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧
      ∀ P : MvPolynomial ι ℚ →+* ℚ, P q ≠ 0 → f (fun i => (P (X i) : ℂ)) ≠ 0 := by
  obtain ⟨p,hp⟩ := regular_pi_complex_iff.mp hf
  have h0 : p ≠ 0 := fun e => h ((hp x).symm.trans (by rw [e,map_zero]))
  obtain ⟨m,hm⟩ : ∃ m, p.coeff m ≠ 0 := by simpa [MvPolynomial.ext_iff] using h0
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ hm
  obtain ⟨q,hq,hq'⟩ := poly_project p l
  refine ⟨q, fun e => hl (by rw [← hq, e, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]), fun P hP e => hP ?_⟩
  have he : MvPolynomial.eval (fun i => P (X i)) = P := by ext <;> simp
  rw [← he, hq', hp, e, map_zero]

open AlgebraicGeometry CategoryTheory in
/-- Rational basic open in the pair space, giving `Rich` on its
rational points. -/
public theorem rich_pair :
    ∃ q : MvPolynomial (Bool × n.Index) ℚ, q ≠ 0 ∧
      ∀ P : Sp ℚ ⟶ n.pairSpace, Sp.pre P q ≠ 0 → Rich n (n.eqn (n.readPair P)) := by
  let mk := (Eqns.coeffIso n.fmt ℂ).symm
  let f (z : Bool × n.Index → ℂ) := mk (fun i => z (false,i) + Complex.I * z (true,i))
  have rf : VRegular f :=
    VRegular.map (f := fun (z : Bool × n.Index → ℂ) i => z (false,i) + Complex.I * z (true,i))
      (vRegular_pi_complex.mpr (by fun_prop)) mk.toLinearMap
  let x (i : Bool × n.Index) := if i.1 then 0 else mk.symm (fermat n) i.2
  have hx : f x = fermat n := by simp [x,f]
  obtain ⟨d,rd,hd,r⟩ := rich_open n rf x (hx.symm ▸ rich_fermat n)
  obtain ⟨q,hq,hq'⟩ := rational_open rd x hd
  exact ⟨q,hq,fun P hP => r _ (hq' _ hP)⟩

public theorem good_fermat : (fermat n).Good := by
  rw [Eqns.jacobian_criterion]
  intro K _ a w hw _
  rw [linearIndependent_unique_iff]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  intro he
  have h := congr_fun he i
  have eq : pderiv i (fermat n 0) = X i ^ (n.d-1) := grad_fermat n i
  rw [Eqns.map_apply, pderiv_map, show (default : n.fmt.I) = 0 from Subsingleton.elim ..,
    eq, map_pow, map_X, map_pow, eval_X] at h
  exact pow_ne_zero _ hi h

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal
