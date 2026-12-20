module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
A Henselian pair lifts étale points. Deduction from the simple-root criterion
via Zariski's Main Theorem and matrix algebra.
-/

namespace OAI.NumberTheory.Transcendence.Henselian

open Polynomial Function
open scoped TensorProduct

universe u v

variable {A R S B : Type*} [CommRing A] [CommRing R] [CommRing S] [CommRing B]

section Separator

variable [Algebra R S] [Algebra R A] [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]

private theorem separator (f g : S →ₐ[R] A) (p : A →+* B)
    (h : ∀ x, p (f x) = p (g x)) :
    ∃ e : A, p e = 1 ∧ ∀ x, e * (f x - g x) = 0 := by
  have hid : IsIdempotentElem (KaehlerDifferential.ideal R S) :=
    (Ideal.cotangent_subsingleton_iff _).mp (inferInstanceAs (Subsingleton Ω[S⁄R]))
  obtain ⟨e, he, he'⟩ := (Ideal.isIdempotentElem_iff_of_fg _
    (KaehlerDifferential.ideal_fg R S)).mp hid
  let l : S ⊗[R] S →ₐ[R] A := Algebra.TensorProduct.lift f g (fun _ _ => .all ..)
  let m := Algebra.TensorProduct.lmul' R (S:=S)
  refine ⟨l (1-e), ?_, fun x => ?_⟩
  · have hem : e ∈ KaehlerDifferential.ideal R S := he'.symm ▸ Submodule.mem_span_singleton_self _
    have hm : m e = 0 := hem
    have eq (t) : p (l t) = p (f (m t)) := by
      induction t using TensorProduct.inductionOn with
      | add _ _ ia ib => simp only [map_add, ia, ib]
      | tmul => simp [m, l, h]
    simp only [map_sub, map_one, eq, hm, map_zero, sub_zero]
  · have hx : x ⊗ₜ[R] (1:S) - (1:S) ⊗ₜ[R] x ∈ KaehlerDifferential.ideal R S := by
      change m _ = 0
      simp [m]
    rw [he'] at hx
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hx
    have eq := congrArg l hz
    simp only [l, map_sub, Algebra.TensorProduct.lift_tmul, map_one, mul_one, one_mul] at eq
    rw [eq]
    change _ * l _ = _
    rw [← map_mul, ← mul_assoc, sub_mul, he.eq, one_mul, sub_self, zero_mul, map_zero]

public theorem unramified_ext (I : Ideal A) (hjac : I ≤ Ideal.jacobson ⊥)
    (f g : S →ₐ[R] A)
    (h : ∀ x, Ideal.Quotient.mk I (f x) = Ideal.Quotient.mk I (g x)) :
    f = g := by
  obtain ⟨e, he, he'⟩ := separator f g (Ideal.Quotient.mk I) h
  have := isLocalHom_of_le_jacobson_bot I hjac
  have ue : IsUnit e := isUnit_of_map_unit _ _ (he.symm ▸ isUnit_one)
  exact AlgHom.ext fun x => sub_eq_zero.mp (ue.mul_right_eq_zero.mp (he' x))

end Separator

variable [Algebra A S] (I : Ideal A)

private theorem separatorPoint [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ e : S, f e = 1 ∧ ∀ x, f x = 0 → e*x ∈ I.map (algebraMap A S) := by
  let J := I.map (algebraMap A S)
  have hJ : J ≤ RingHom.ker f := Ideal.map_le_iff_le_comap.mpr <| by
    intro a ha
    change f (algebraMap _ _ a) = _
    rw [f.commutes]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let p := Ideal.Quotient.lift J f.toRingHom (fun _ hx => hJ hx)
  let r := Ideal.quotientMapₐ (I:=I) J (Algebra.ofId A S)
    (fun _ ha => Ideal.mem_map_of_mem (algebraMap A S) ha)
  have pr (x) : p (r x) = x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact f.commutes a
  obtain ⟨e, he, he'⟩ := separator (Ideal.Quotient.mkₐ A J) (r.comp f) p
    (fun x => (pr (f x)).symm)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨e, he, fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  specialize he' x
  rw [AlgHom.comp_apply, hx, map_zero, sub_zero] at he'
  rwa [map_mul]

/-- Common denominator integralizing a finite set, normalized to 1 at the point.
Patch the denominators from ZMT. -/
private theorem denominator [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) (s : Finset S) :
    ∃ d, f d = 1 ∧ ∀ x ∈ s, IsIntegral A (d*x) := by
  let M : Ideal (A ⧸ I) := {
    carrier := {a | ∃ d, f d = a ∧ ∀ x ∈ s, IsIntegral A (d*x)}
    zero_mem' := ⟨0, map_zero _, fun _ _ => by rw [zero_mul]; exact isIntegral_zero⟩
    add_mem' := by
      rintro _ _ ⟨d, rfl, h⟩ ⟨d', rfl, h'⟩
      exact ⟨_, map_add .., fun x hx => by rw [add_mul]; exact (h x hx).add (h' x hx)⟩
    smul_mem' := by
      rintro a _ ⟨d, rfl, h⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      refine ⟨algebraMap A S a * d, ?_, fun x hx => ?_⟩
      · rw [map_mul, f.commutes]; rfl
      · rw [mul_assoc]; exact (isIntegral_algebraMap).mul (h x hx)
  }
  change 1 ∈ M
  rw [← Ideal.eq_top_iff_one]
  by_contra h
  obtain ⟨p, hp, hmp⟩ := Ideal.exists_le_maximal M h
  let q := p.comap f
  obtain ⟨d, hd, hd', hd''⟩ := Algebra.zariskisMainProperty_iff.mp
    (Algebra.ZariskisMainProperty.of_finiteType (R:=A) q)
  choose n hn using hd''
  apply hd
  apply (inferInstance : q.IsPrime).mem_of_pow_mem (s.sup n)
  apply hmp
  refine ⟨_, rfl, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f:=n) hx)
  rw [hm, add_comm, pow_add, mul_assoc]
  exact (hd'.pow m).mul (hn x)

private theorem finiteModel [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ (B : Subalgebra A S) (d : S), Module.Finite A B ∧
      f d = 1 ∧ d ∈ B ∧ ∀ y, ∃ n : ℕ, d ^ n * y ∈ B := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R:=A) (A:=S))
  obtain ⟨d, hd, h⟩ := denominator I f (insert 1 s)
  let B := Algebra.adjoin A ((d * ·) '' ↑(insert 1 s))
  have hB (x) (hx : x ∈ insert 1 s) : d*x ∈ B := Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have hdB : d ∈ B := mul_one d ▸ hB 1 (by simp)
  refine ⟨B, d, Algebra.finite_adjoin_of_finite_of_isIntegral
    ((Finset.finite_toSet _).image _) ?_, hd, hdB, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; exact h x hx
  intro y
  have hy : y ∈ Algebra.adjoin A (s : Set S) := hs.symm ▸ trivial
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, (pow_one d).symm ▸ hB x (Finset.mem_insert_of_mem hx)⟩
  | algebraMap => exact ⟨0, by rw [pow_zero, one_mul]; exact B.algebraMap_mem _⟩
  | add _ _ _ _ i j =>
    obtain ⟨n, hn⟩ := i; obtain ⟨m, hm⟩ := j
    refine ⟨n+m, ?_⟩
    rw [pow_add, mul_add]
    exact B.add_mem (by rw [mul_comm (d^n), mul_assoc]; exact B.mul_mem (B.pow_mem hdB _) hn)
      (by rw [mul_assoc]; exact B.mul_mem (B.pow_mem hdB _) hm)
  | mul _ _ _ _ i j =>
    obtain ⟨n, hn⟩ := i; obtain ⟨m, hm⟩ := j
    exact ⟨n+m, by rw [pow_add, mul_mul_mul_comm]; exact B.mul_mem hn hm⟩

open Filter in
/-- Find finite module M, x in M multiplying it into itself with rank-one
specialization; powers of x also send any element into M. -/
private theorem model [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ (M : Submodule A S) (x : S), M.FG ∧ x ∈ M ∧ f x = 1 ∧
      (∀ y ∈ M, ∀ a, Ideal.Quotient.mk I a = f y → x*y - a • x ∈ I • M) ∧
      (∀ y, ∃ n : ℕ, x^n * y ∈ M) := by
  obtain ⟨B, d, hfin, h1, hd, h⟩ := finiteModel I f
  obtain ⟨e, he, hsep⟩ := separatorPoint I f
  let M := B.toSubmodule
  have hB (y) : ∀ᶠ n : ℕ in atTop, d^n*y ∈ M := by
    obtain ⟨m, hm⟩ := h y
    refine (eventually_ge_atTop m).mono fun n hn => ?_
    rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc]
    exact B.mul_mem (B.pow_mem hd _) hm
  have hI (y) (hy : y ∈ I • (⊤ : Submodule A S)) :
      ∀ᶠ n : ℕ in atTop, d^n*y ∈ I • M :=
    Submodule.smul_induction_on hy
      (fun a ha b _ => (hB b).mono fun n hn => by
        rw [mul_smul_comm]; exact Submodule.smul_mem_smul ha hn)
      (fun _ _ i j => (i.and j).mono fun n hn => by rw [mul_add]; exact add_mem hn.1 hn.2)
  have fg : M.FG := Module.Finite.iff_fg.mp hfin
  obtain ⟨s, hs⟩ := fg
  have htest (y : S) : ∀ᶠ n : ℕ in atTop,
      ∃ a, Ideal.Quotient.mk I a = f y ∧ d^n*e*y - a • (d^n*e) ∈ I • M := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f y)
    have hfy : f (y - algebraMap A S a) = 0 := by
      rw [map_sub, f.commutes, sub_eq_zero]; exact ha.symm
    refine (hI (e * (y - algebraMap A S a)) ?_).mono fun n hn => ⟨a, ha, ?_⟩
    swap
    · rwa [Algebra.smul_def a, mul_comm (algebraMap _ _ _), ← mul_sub, mul_assoc]
    · rw [Ideal.smul_top_eq_map]
      exact hsep _ hfy
  obtain ⟨m, hm⟩ := h e
  obtain ⟨n, hn, hxe, hx⟩ := ((eventually_ge_atTop (m+1)).and
    ((hB e).and (eventually_all.mpr (fun y : s => htest y)))).exists
  let x := d^n*e
  refine ⟨M, x, ⟨s, hs⟩, hxe, by simp [x, h1, he], fun y hy a ha => ?_, fun y => ?_⟩
  · have hr : ∃ a, Ideal.Quotient.mk I a = f y ∧ x*y - a • x ∈ I • M := by
      clear ha a
      rw [← hs] at hy
      induction hy using Submodule.span_induction with
      | mem z hz => exact hx ⟨z, hz⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ i j =>
        obtain ⟨a, ha, ha'⟩ := i
        obtain ⟨b, hb, hb'⟩ := j
        exact ⟨a+b, by rw [map_add, map_add, ha, hb], by
          rw [mul_add, add_smul, add_sub_add_comm]; exact add_mem ha' hb'⟩
      | smul c _ _ i =>
        obtain ⟨a, ha, ha'⟩ := i
        refine ⟨c*a, ?_, ?_⟩
        · rw [map_mul, map_smul, ha, Algebra.smul_def]; rfl
        · rw [mul_smul_comm, mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha'
    obtain ⟨b, hb, hb'⟩ := hr
    rw [← sub_add_cancel (x*y - _) (b • x - a • x), sub_sub_sub_cancel_right, ← sub_smul]
    exact add_mem hb' (Submodule.smul_mem_smul (Ideal.Quotient.eq.mp (hb.trans ha.symm)) hxe)
  · obtain ⟨k, hk⟩ := h y
    have hx' : x = (d^(n-(m+1)) * (d^m*e)) * d := by
      rw [mul_assoc, mul_assoc, mul_comm e, ← mul_assoc (d ^ m), ← pow_succ, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hn]
    refine ⟨k, ?_⟩
    rw [hx', mul_pow, mul_assoc]
    exact B.mul_mem (B.pow_mem (B.mul_mem (B.pow_mem hd _) hm) k) hk

public theorem exists_combination {D ι : Type*} [AddCommMonoid D] [Module A D]
    [Fintype ι] (s : ι → D) (d : D) (hd : d ∈ I • Submodule.span A (Set.range s)) :
    ∃ c : ι → A, (∀ i, c i ∈ I) ∧ ∑ i, c i • s i = d := by
  refine Submodule.smul_induction_on hd (fun a ha y hy => ?_) (fun _ _ h k => ?_)
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp hy
    exact ⟨fun i => a*c i, fun _ => Ideal.mul_mem_right _ _ ha, by
      rw [Finset.smul_sum]; simp_rw [mul_smul]⟩
  · obtain ⟨c, hc, rfl⟩ := h
    obtain ⟨d, hd, rfl⟩ := k
    exact ⟨fun i => c i + d i, fun i => add_mem (hc i) (hd i), by
      simp_rw [add_smul, Finset.sum_add_distrib]⟩

open Matrix in
private lemma ch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι A) (v : ι → S) (x : S)
    (h : ∀ j, ∑ i, N i j • v i = x * v j) (j) :
    aeval x N.charpoly * v j = 0 := by
  let T := (aeval x).mapMatrix N.charmatrix
  have eq : T = diagonal (fun _ => x) - N.map (algebraMap A S) := by
    ext i k
    change aeval x (N.charmatrix i k) = _
    rw [charmatrix_apply]
    by_cases i = k <;> simp [*]
  have hv : v ᵥ* T = 0 := by
    rw [eq, vecMul_sub, sub_eq_zero]
    funext k
    rw [vecMul_diagonal, mul_comm, ← h]
    exact Finset.sum_congr rfl (fun i _ => by rw [Algebra.smul_def, mul_comm]; rfl)
  have hz := congrArg (fun u => u ᵥ* T.adjugate) hv
  rw [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, zero_vecMul] at hz
  rw [charpoly, AlgHom.map_det]
  exact congrFun hz j

private lemma polynomial
    (f : S →ₐ[A] A ⧸ I) (M : Submodule A S) (x : S) (fg : M.FG)
    (hx : x ∈ M) (hf : f x = 1)
    (h : ∀ y ∈ M, ∀ a, Ideal.Quotient.mk I a = f y → x*y - a • x ∈ I • M) :
    ∃ (P : A[X]) (n : ℕ), P.Monic ∧
      P.map (Ideal.Quotient.mk I) = (X-1)*X^n ∧ aeval x P * x = 0 := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  let v : Fin (n+1) → S := Fin.cons x s
  have hv (i) : v i ∈ M := by
    cases i using Fin.cases with
    | zero => exact hx
    | succ i =>
      rw [← hs]; exact Submodule.subset_span ⟨i, by simp [v]⟩
  choose a ha using fun i => Ideal.Quotient.mk_surjective (f (v i))
  choose c hc hc' using fun j => exists_combination I s _
    (hs.symm ▸ h _ (hv j) _ (ha j))
  let N : Matrix (Fin (n+1)) (Fin (n+1)) A :=
    Matrix.of (fun i j => (Fin.cons (a j) (c j) : Fin (n+1) → A) i)
  let N' := N.map (Ideal.Quotient.mk I)
  have hzero (i : Fin n) (j) : N' i.succ j = 0 := by
    simpa [N', N] using Ideal.Quotient.eq_zero_iff_mem.mpr (hc j i)
  have h₀ : N' 0 0 = 1 := (ha 0).trans hf
  refine ⟨N.charpoly, n, N.charpoly_monic, ?_, ch N v x (fun j => ?_) 0⟩
  · rw [← Matrix.charpoly_map, Matrix.charpoly_of_isUpperTriangular N', Fin.prod_univ_succ]
    · simp [hzero, h₀]
    · intro i j hlt
      cases i using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hlt).elim
      | succ => exact hzero ..
  · rw [Fin.sum_univ_succ]
    simpa [N, v] using (congrArg (a j • x + ·) (hc' j))

public theorem isUnit [HenselianRing A I] (a : A)
    (ha : IsUnit (Ideal.Quotient.mk I a)) : IsUnit a :=
  letI := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
  isUnit_of_map_unit _ _ ha

private lemma eigen [HenselianRing A I] (f : S →ₐ[A] A ⧸ I)
    (x : S) (hf : f x = 1)
    (P : A[X]) (n : ℕ) (hm : P.Monic)
    (h : P.map (Ideal.Quotient.mk I) = (X-1)*X^n)
    (hz : aeval x P * x = 0) :
    ∃ (e : S) (a : A), f e = 1 ∧ IsUnit a ∧ x * e = a • e := by
  have hp : P.eval 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, h]
    simp
  have hd : Ideal.Quotient.mk I ((derivative P).eval 1) = 1 := by
    rw [← eval_map_apply, ← derivative_map, h]; simp
  obtain ⟨a, ha, h₁⟩ := HenselianRing.is_henselian P hm 1 hp (hd.symm ▸ isUnit_one)
  rw [← Ideal.Quotient.eq, map_one] at h₁
  obtain ⟨Q, hq⟩ := dvd_iff_isRoot.mpr ha
  have hQ : Ideal.Quotient.mk I (Q.eval 1) = 1 := by
    rw [hq, derivative_mul, eval_add, eval_mul, eval_mul, eval_sub, eval_X,
      eval_C, map_add, map_mul, map_mul, map_sub, map_sub, h₁] at hd
    simpa using hd
  refine ⟨aeval x Q * x, a, ?_, isUnit I _ (h₁.symm ▸ isUnit_one), ?_⟩
  · rw [map_mul, ← aeval_algHom_apply, hf, mul_one]
    simpa using (show aeval (algebraMap A (A ⧸ I) 1) Q = 1 by
      rw [aeval_algebraMap_apply]; exact hQ)
  · rw [hq, map_mul, map_sub, aeval_X, aeval_C, mul_assoc, sub_mul, sub_eq_zero] at hz
    rwa [Algebra.smul_def]

variable [HenselianRing A I]

private lemma cyclic [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ e : S, f e = 1 ∧ ∀ y : S, y*e ∈ A ∙ e := by
  obtain ⟨M, x, fg, hx, hf, h, h'⟩ := model I f
  obtain ⟨P, n, hP, sp, hz⟩ := polynomial I f M x fg hx hf h
  obtain ⟨e, a, he, ua, hxe⟩ := eigen I f x hf P n hP sp hz
  have eq (y) : x*y*e = a • (y*e) := by
    rw [mul_comm x, mul_assoc, hxe, mul_smul_comm]
  let N := M.map (LinearMap.mulRight A e)
  have hN : N ≤ A ∙ e := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot (fg.map _) (HenselianRing.jac (I:=I))
    rintro _ ⟨y, hy, rfl⟩
    apply (Submodule.smul_mem_iff_of_isUnit _ ua).mp
    change a • (y*e) ∈ _
    rw [← eq, ← Submodule.map_smul'']
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (f y)
    refine Submodule.mem_sup.mpr ⟨b • (x*e), ?_, (x*y - b • x)*e, ⟨_, h y hy _ hb, rfl⟩, ?_⟩
    · rw [hxe, ← mul_smul]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
    · rw [sub_mul, smul_mul_assoc, add_sub_cancel]
  refine ⟨e, he, fun y => ?_⟩
  obtain ⟨m, hm⟩ := h' y
  induction m generalizing y with
  | zero =>
    rw [pow_zero, one_mul] at hm
    exact hN ⟨_, hm, rfl⟩
  | succ m ih =>
    rw [pow_succ, mul_assoc] at hm
    apply (Submodule.smul_mem_iff_of_isUnit _ ua).mp
    rw [← eq]
    exact ih _ hm

private lemma regular [Module.Flat A S] (f : S →ₐ[A] A ⧸ I)
    (e : S) (he : f e = 1) (a b : A) (h : a • e = b • e) : a = b := by
  obtain ⟨k, c, y, hc, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f:=fun _ : Unit => a-b) (x:=fun _ => e) (by simp [sub_smul, h])
  choose r hr using fun j => Ideal.Quotient.mk_surjective (f (y j))
  have hu : IsUnit (∑ j, c () j * r j) := by
    apply isUnit I
    have eq : Ideal.Quotient.mk I (∑ j, c () j * r j) = 1 := by
      rw [← he, show e = _ from hc (), map_sum, map_sum]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [map_mul, hr, map_smul, Algebra.smul_def]; rfl)
    exact eq.symm ▸ isUnit_one
  apply sub_eq_zero.mp
  apply hu.mul_left_eq_zero.mp
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [← mul_assoc, show (a-b)*c () j = 0 from by simpa using hz j, zero_mul]

public theorem etale_lift [Algebra.Etale A S] (f : S →ₐ[A] A ⧸ I) :
    ∃ g : S →ₐ[A] A, ∀ y, Ideal.Quotient.mk I (g y) = f y := by
  obtain ⟨e, he, h⟩ := cyclic I f
  choose g hg using fun y => Submodule.mem_span_singleton.mp (h y)
  refine ⟨{ toFun := g
            map_one' := regular I f e he _ _ (by rw [hg, one_mul, one_smul])
            map_zero' := regular I f e he _ _ (by rw [hg, zero_mul, zero_smul])
            map_mul' := fun y z => regular I f e he _ _ (by
              rw [hg, mul_assoc, ← hg z, mul_smul_comm, ← hg y, ← mul_smul, mul_comm])
            map_add' := fun y z => regular I f e he _ _ (by rw [hg, add_mul, add_smul, hg, hg])
            commutes' := fun a => regular I f e he _ _ (by rw [hg, Algebra.smul_def]; rfl) },
    fun y => ?_⟩
  have hy := congrArg f (hg y)
  rw [map_smul, map_mul, he, Algebra.smul_def, mul_one, mul_one] at hy
  exact hy

end OAI.NumberTheory.Transcendence.Henselian
