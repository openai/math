module

public import OAI.NumberTheory.Transcendence.Geo.Log.Hol
public import OAI.NumberTheory.Transcendence.Geo.Log.OmegaBC
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Absolute differentials at analytic stalks

We prove base change for absolute differentials (algebraic over the
ground field vs holomorphic) at arbitrary analytic stalks of schemes,
also with strict log structures. Use the free holomorphic ring universal
property testing square-zero extensions; this avoids smoothness assumptions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Topology Filter Analytic HolRing

namespace HolThickening

open TrivSqZeroExt

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
  [Algebra ℂ A] [HolRing A]
  {ι κ : Type} [Fintype ι] [Fintype κ]

private lemma op_sum {J : Type} (s : Finset J) {f : J → (ι → ℂ) → ℂ} {v : ι → A}
    (h : ∀ j, AnalyticAt ℂ (f j) (value ∘ v)) :
    op (fun x => ∑ j ∈ s, f j x) v = ∑ j ∈ s, op (f j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_const]
  | @insert a s hs ih =>
    simp only [Finset.sum_insert hs]
    rw [op_add (h _) (s.analyticAt_fun_sum fun _ _ => h _), ih]

private lemma op_pd_comp {v : ι → A} {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)}
    (hf : AnalyticAt ℂ f (g (value ∘ v))) (hg : AnalyticAt ℂ g (value ∘ v)) (i : ι) :
    op (pd i (fun x => f (g x))) v =
    ∑ j, op (pd j f) (fun k => op (fun x => g x k) v) * op (pd i (fun x => g x j)) v := by
  have af j := (analyticAt_pd hf j).fun_comp hg
  have ag j := analyticAt_pd ((analyticAt_coord j).fun_comp hg) i
  calc
    _ = op (fun x => ∑ j, pd j f (g x) * pd i (fun z => g z j) x) v := by
      apply op_congr
      filter_upwards [hg.eventually_analyticAt, hg.continuousAt.eventually hf.eventually_analyticAt]
        with z q r
      exact pd_comp r (fun j => (analyticAt_coord j).fun_comp q) i
    _ = _ := by
      rw [op_sum _ (fun j => (af j).fun_mul (ag j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [op_mul (af j) (ag j), op_comp (analyticAt_pd hf j) hg]

private noncomputable local instance alg :
    Algebra ℂ (TrivSqZeroExt A M) :=
  ((inlHom A M).comp (algebraMap ℂ A)).toAlgebra

private def projAlg : TrivSqZeroExt A M →ₐ[ℂ] A where
  toFun := fst
  map_add' _ _ := rfl
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

open scoped Classical in
private def operation (f : (ι → ℂ) → ℂ) (v : ι → TrivSqZeroExt A M) : TrivSqZeroExt A M :=
  ⟨op f (fst ∘ v), if AnalyticAt ℂ f (value ∘ (fst ∘ v)) then
    ∑ i, op (pd i f) (fst ∘ v) • (v i).snd else 0⟩

variable {v : ι → TrivSqZeroExt A M} {f g : (ι → ℂ) → ℂ}

section
omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M]
private lemma fst_op : (operation f v).fst = op f (fst ∘ v) := rfl

private lemma snd_op (h : AnalyticAt ℂ f (value ∘ (fst ∘ v))) :
    (operation f v).snd = ∑ i, op (pd i f) (fst ∘ v) • (v i).snd := by
  unfold operation; rw [ite_eq_left h]; rfl

private lemma undef (h : ¬ AnalyticAt ℂ f (value ∘ (fst ∘ v))) : operation f v = 0 :=
  TrivSqZeroExt.ext (op_undefined h) (ite_eq_right h)

private lemma congr_op (h : f =ᶠ[𝓝 (value ∘ (fst ∘ v))] g) :
    operation f v = operation g v := by
  by_cases hf : AnalyticAt ℂ f (value ∘ (fst ∘ v))
  · refine TrivSqZeroExt.ext (op_congr h) ?_
    rw [snd_op hf, snd_op (hf.congr h)]
    refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
    exact op_congr (h.eventuallyEq_nhds.mono fun _ hy => pd_congr hy i)
  · rw [undef hf, undef (fun hg => hf (hg.congr h.symm))]

private lemma add_op (hf : AnalyticAt ℂ f (value ∘ (fst ∘ v)))
    (hg : AnalyticAt ℂ g (value ∘ (fst ∘ v))) :
    operation (fun x => f x + g x) v = operation f v + operation g v := by
  refine TrivSqZeroExt.ext (op_add hf hg) ?_
  rw [snd_op (hf.fun_add hg), snd_add, snd_op hf, snd_op hg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_smul, ← op_add (analyticAt_pd hf i) (analyticAt_pd hg i)]
  congr 1
  apply op_congr
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hz hz'
  rw [pd, fderiv_fun_add hz.differentiableAt hz'.differentiableAt]
  rfl

end

private lemma mul_op (hf : AnalyticAt ℂ f (value ∘ (fst ∘ v)))
    (hg : AnalyticAt ℂ g (value ∘ (fst ∘ v))) :
    operation (fun x => f x * g x) v = operation f v * operation g v := by
  refine TrivSqZeroExt.ext (op_mul hf hg) ?_
  rw [snd_op (hf.fun_mul hg), snd_mul, op_smul_eq_smul, fst_op, fst_op, snd_op hf, snd_op hg,
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_smul, ← mul_smul, ← add_smul, ← op_mul hf (analyticAt_pd hg i),
    ← op_mul hg (analyticAt_pd hf i),
    ← op_add (hf.fun_mul (analyticAt_pd hg i)) (hg.fun_mul (analyticAt_pd hf i))]
  congr 1
  apply op_congr
  filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hz hz'
  rw [pd, fderiv_fun_mul hz.differentiableAt hz'.differentiableAt]
  rfl

omit [Module Aᵐᵒᵖ M] [IsCentralScalar A M] in
private lemma comp_op {f : (κ → ℂ) → ℂ} {g : (ι → ℂ) → (κ → ℂ)}
    (hf : AnalyticAt ℂ f (g (value ∘ (fst ∘ v)))) (hg : AnalyticAt ℂ g (value ∘ (fst ∘ v))) :
    operation (fun z => f (g z)) v = operation f (fun j => operation (fun z => g z j) v) := by
  refine TrivSqZeroExt.ext (op_comp hf hg) ?_
  have ag j := (analyticAt_coord j).fun_comp hg
  have e : value ∘ fst ∘ (fun j => operation (fun z => g z j) v) =
      g (value ∘ fst ∘ v) := funext fun j => value_op (ag j)
  rw [snd_op (hf.fun_comp hg), snd_op (e.symm ▸ hf)]
  simp only [op_pd_comp hf hg, snd_op (ag _), Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

local instance hol : HolRing (TrivSqZeroExt A M) where
  value := value.comp projAlg
  op := operation
  op_undefined := undef
  value_op {_} _ {_ v} h := value_op (v := fst ∘ v) h
  op_congr := congr_op
  op_const c v := by
    refine TrivSqZeroExt.ext (op_const c _) ?_
    rw [snd_op analyticAt_const]
    change _ = 0
    apply Finset.sum_eq_zero
    intro i _
    rw [show pd i (fun _ => c) = (fun _ => 0) from funext fun x => by simp [pd],
      op_const, map_zero, zero_smul]
  op_coord {ι} _ j v := by
    classical
    refine TrivSqZeroExt.ext (op_coord j _) ?_
    rw [snd_op (analyticAt_coord j)]
    have h (i : ι) : pd i (fun z => z j) = fun _ => if i = j then 1 else 0 :=
      funext fun _ => pd_coord _ _ _
    simp [h, op_const, apply_ite]
  op_add := add_op
  op_mul := mul_op
  op_comp := comp_op

private def proj : HolRing.Hom (TrivSqZeroExt A M) A where
  toAlgHom := projAlg
  value' _ := rfl
  op' _ _ := rfl

private lemma isOrd (g : HolRing.Hom A (TrivSqZeroExt A M))
    (h : ∀ x, (g x).fst = x) :
    (Diff.hol (Prelog.triv A)).IsOrd (RingHom.id A) (fun x => (g x).snd) where
  add x y := by rw [map_add]; rfl
  mul x y := by rw [map_mul, snd_mul, op_smul_eq_smul, h, h]; rfl
  const := by rintro _ ⟨z, rfl⟩; rw [AlgHomClass.commutes]; rfl
  chain := by
    rintro n _ v _ ⟨p, hp, rfl, rfl⟩
    rw [g.map_op]
    have e : fst ∘ (fun i => g (v i)) = v := funext fun _ => h _
    exact (snd_op (show AnalyticAt ℂ p (value ∘ (fst ∘ (fun i => g (v i)))) from
      e.symm ▸ hp)).trans (by rw [e]; rfl)

private lemma extend {S R : Type} [CommRing S] [CommRing R]
    {σ : S →+* R} {c : R →+* ℂ}
    {N : Type*} [AddCommGroup N] [Module (Free σ c) N] {δ : R → N}
    (h : (Diff.over (Prelog.triv R) σ).IsOrd (Free.ι σ c) δ) :
    ∃ d, (Diff.hol (Prelog.triv (Free σ c))).IsOrd (RingHom.id _) d ∧
      ∀ x, d (Free.ι σ c x) = δ x := by
  let : Module (Free σ c)ᵐᵒᵖ N :=
    Module.compHom N (RingEquiv.toOpposite _).symm.toRingHom
  let : IsCentralScalar (Free σ c) N := ⟨fun _ _ => rfl⟩
  let f : R →+* TrivSqZeroExt (Free σ c) N :=
    { toFun := fun x => ⟨Free.ι σ c x, δ x⟩
      map_add' := fun x y => TrivSqZeroExt.ext (map_add (Free.ι σ c) x y) (h.add x y)
      map_zero' := TrivSqZeroExt.ext (map_zero (Free.ι σ c)) (h.const ⟨0, map_zero σ⟩)
      map_one' := TrivSqZeroExt.ext (map_one (Free.ι σ c)) h.one
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul (Free.ι σ c) x y) (h.mul x y) }
  obtain ⟨g, hg⟩ := Free.exists_lift σ c f (Free.value_ι σ c) (fun s =>
    TrivSqZeroExt.ext (Free.ι_base σ c s) (h.const ⟨s, rfl⟩))
  have e : proj.comp g = .id _ := Free.hom_ext fun x => congrArg fst (hg x)
  exact ⟨_, isOrd g (DFunLike.congr_fun e), fun x => congrArg snd (hg x)⟩

end HolThickening

public section

namespace Diff

open Prelog

variable {S R : Type} [CommRing S] [CommRing R]
  {σ : S →+* R} {c : R →+* ℂ} {P : Prelog R} {Q : Prelog (Free σ c)}

theorem allows_free (φ : P.Hom Q (Free.ι σ c)) :
    (over P σ).Allows (hol Q) φ :=
  allows_over (fun x => by rw [Free.ι_base, hol_dx_const])

theorem OmegaBC.free_triv (σ : S →+* R) (c : R →+* ℂ) :
    (over (triv R) σ).OmegaBC (hol (triv _)) (trivHom _ (Free.ι σ c)) := by
  apply criterion (allows_free _)
  · intro N _ _ δ τ h
    obtain ⟨d, hd, e⟩ := HolThickening.extend h.isOrd
    exact ⟨_, _, hd.triv, e, fun _ => h.log_one.symm⟩
  · intro N _ _ u v h _
    refine triv_ext fun x => ?_
    obtain ⟨ι, inst, w, p, hp, rfl⟩ := Free.exists_op x
    have ha : AnalyticAt ℂ p (value ∘ Free.ι σ c ∘ w) := by
      simpa only [comp_def, Free.value_ι]
    rw [hol_dx_op _ ha, map_sum, map_sum]
    simp only [map_smul, comp_apply, h]

theorem OmegaBC.free {φ : P.Hom Q (Free.ι σ c)} (h : φ.IsStrict) :
    (over P σ).OmegaBC (hol Q) φ :=
  of_strict_image (free_triv σ c) h (allows_free _) (fun _ => False.elim)

open CategoryTheory AlgebraicGeometry

section scheme

variable {X S : Scheme.{0}} {π : X ⟶ S} {s : S.pt ℂ}

theorem OmegaBC.anOs (x : π.An s) {P : Prelog (X.Os x.1.support)} {Q : Prelog (π.AOs x)}
    {φ : P.Hom Q (π.anOs x)} (h : φ.IsStrict) :
    (over P (π.mapOs x.1.support)).OmegaBC (hol Q) φ := by
  have e : ∀ y (hy : π x.1.support = y),
      over P (π.mapOs _) = over P (π.mapOs' _ y hy) := by
    intro y hy; subst y; rfl
  rw [e _ (π.support_eq x)]
  exact free (σ := π.baseOs x) (c := x.1.evalOs) h

end scheme

theorem OmegaBC.rel_over {A B : Type*} [CommRing A] [CommRing B] {P : Prelog B}
    {f : A →+* B} (a : (units A).Hom P f) :
    (Diff.rel a).OmegaBC (over P f) (.id _) := by
  refine of_id (allows_rel (over_dx P f) ?_) (allows_over (rel_dx a))
  intro x
  change (over P f).dlog (a.map x) = 0
  have hu : IsUnit (P.α (a.map x)) := by
    rw [a.comm]
    exact (Units.isUnit x).map f
  apply hu.smul_eq_zero.mp
  rw [← dx_α, a.comm, over_dx]

/-- Base change at the analytification morphism for absolute differentials,
also with log structures (strict on X and trivial on base). -/
theorem OmegaBC.anOs_rel {X S : Scheme.{0}} {π : X ⟶ S} {s : S.pt ℂ}
    (x : π.An s) {P : Prelog (X.Os x.1.support)} {Q : Prelog (π.AOs x)}
    (a : (units (S.Os _)).Hom P (π.mapOs x.1.support))
    {φ : P.Hom Q (π.anOs x)} (h : φ.IsStrict) :
    (Diff.rel a).OmegaBC (hol Q) φ :=
  (anOs x h).comp (rel_over a)

end Diff

end

end OAI.NumberTheory.Transcendence
