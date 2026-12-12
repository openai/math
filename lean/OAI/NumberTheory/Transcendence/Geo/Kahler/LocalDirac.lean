module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtD
public import OAI.NumberTheory.Transcendence.Geo.Kahler.TangentStar
public import OAI.NumberTheory.Transcendence.Geo.Kahler.EllipticChart
import Mathlib.Tactic.Module

/-!
# Local formulas and smoothness

Smooth dependence of the lowering operator in the positive cone follows
by solving a nondegenerate linear system (two commutation relations).
We deduce the local Dirac operator preserves smooth dependence, and compute
its symbol.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Module Ext
open scoped ComplexConjugate ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [FiniteDimensional ℝ F]


open scoped ContDiff
open Filter Topology

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private lemma post {M N : Type*} [NormedAddCommGroup M] [NormedAddCommGroup N]
    [NormedSpace ℝ M] [NormedSpace ℝ N] [FiniteDimensional ℝ M]
    (f : M →ₗ[ℝ] N) {s : Set G} {g : G → M} (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun x => f (g x)) s :=
  f.toContinuousLinearMap.contDiff.comp_contDiffOn hg

section

local notation "A" => Ext E →L[ℂ] Ext E

open LieAlgebra (ad)
private lemma lower_smooth_aux {s : Set G} {τ : G → Ext E}
    (hτ : ContDiffOn ℝ ∞ τ s) (hp : ∀ x ∈ s, Positive (τ x)) :
    ContDiffOn ℝ ∞ (fun x => LinearMap.toContinuousLinearMap (lower (τ x))) s := by
  let c : End ℂ (Ext E) ≃ₗ[ℂ] (A) := LinearMap.toContinuousLinearMap
  let h : End ℂ (Ext E) := extWeight
  let e := Algebra.lmul ℂ (Ext E)
  let L₁ : End ℂ (End ℂ (Ext E)) := ad ℂ _ h - (-2:ℂ) • LinearMap.id
  let L₂ (w : Ext E) : End ℂ (End ℂ (Ext E)) := ad ℂ _ (e w)
  let L (x : G) := ((c.conj L₁).prod (c.conj (L₂ (τ x)))).restrictScalars ℝ

  let y : (A) × (A) := (0, c h)
  have eqn (x : G) (hx : x ∈ s) (a) :
      L x a = y ↔ a = c (lower (τ x)) := by
    obtain ⟨a,rfl⟩ := c.surjective a
    change (c (L₁ (c.symm _)), c (L₂ (τ x) (c.symm _))) = (0, c h) ↔ _
    rw [c.symm_apply_apply, Prod.mk.injEq, ← map_zero c, c.injective.eq_iff,
      c.injective.eq_iff, c.injective.eq_iff]
    exact ⟨fun ha => (hp x hx).triple.f_unique a (sub_eq_zero.mp ha.1) ha.2,
      fun ha => ha.symm ▸ ⟨sub_eq_zero.mpr (hp x hx).triple.hf, (hp x hx).triple.ef⟩⟩
  apply contDiffOn_linear_solution (W := (A) × (A)) L
  · intro a
    let m : Ext E →ₗ[ℂ] (A) :=
      c.toLinearMap.comp (((ad ℂ _).toLinearMap.flip (c.symm a)).comp e.toLinearMap)
    have hs := post (N := (A)) (m.restrictScalars ℝ) hτ
    exact (contDiffOn_const (c := (c.conj L₁) a)).prodMk hs
  · intro x hx a b hab
    let d := c (lower (τ x))
    have : a - b + d = d := (eqn x hx _).mp (by
      rw [map_add, map_sub, hab, sub_self, zero_add]
      exact (eqn x hx d).mpr rfl)
    exact sub_eq_zero.mp (add_right_cancel (this.trans (zero_add d).symm))
  · exact contDiffOn_const.congr fun x hx => (eqn x hx _).mpr rfl

end

section

variable {s : Set G} {τ : G → Ext E} {a : G → Ext E}
  (hτ : ContDiffOn ℝ ∞ τ s) (hp : ∀ x ∈ s, Positive (τ x))
include hτ hp

lemma lower_smooth (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (fun x => lower (τ x) (a x)) s := by
  let r := ContinuousLinearMap.restrictScalarsL ℂ (Ext E) (Ext E) ℝ ℝ
  exact (r.contDiff.comp_contDiffOn (lower_smooth_aux hτ hp)).clm_apply ha

omit hτ hp [NormedSpace ℂ E] in
private lemma exp_smooth (f : G → End ℂ (Ext E))
    (hf : ∀ b, ContDiffOn ℝ ∞ b s → ContDiffOn ℝ ∞ (fun x => f x (b x)) s)
    (n : ℕ) (hn : ∀ x ∈ s, f x ^ n = 0)
    (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (fun x => LefTriple.exp (f x) (a x)) s := by
  have hs (i : ℕ) : ContDiffOn ℝ ∞ (fun x => (f x ^ i) (a x)) s := by
    induction i with
    | zero => simpa
    | succ i ih =>
      simp only [pow_succ', End.mul_apply]
      exact hf _ ih
  refine (ContDiffOn.sum (s := Finset.range n)
    (f := fun i x => (i.factorial : ℂ)⁻¹ • (f x ^ i) (a x)) (fun i _ =>
    (contDiffOn_const (c := (i.factorial : ℂ)⁻¹)).smul (hs i))).congr fun x hx => ?_
  exact LefTriple.exp_apply_eq_sum ⟨n,hn x hx⟩ (by rw [hn x hx]; rfl)

lemma hstar_smooth (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (fun x => hstar (τ x) (a x)) s := by
  let n := finrank ℂ E + 1
  let f (x : G) := -lower (τ x)
  have hf (b : G → Ext E) (hb : ContDiffOn ℝ ∞ b s) :
      ContDiffOn ℝ ∞ (fun x => LefTriple.exp (f x) (b x)) s := by
    refine exp_smooth f (fun _ hc => (lower_smooth hτ hp hc).neg) n ?_ hb
    intro x _
    unfold f
    rw [neg_pow, lower_nil _ _ (by omega), mul_zero]
  have hu := hf _ (exp_smooth (fun x => Algebra.lmul ℂ _ (τ x)) (fun _ hc => hτ.mul hc)
    n (fun x hx => (hp x hx).raise_nil _ (by omega)) (hf _ ha))
  refine (post (weil.symm.toLinearMap.restrictScalars ℝ) hu).congr fun x hx => ?_
  rw [(hp x hx).hstar_eq, LefTriple.weyl_apply]
  rfl

lemma hstar_symm_smooth (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (fun x => (hstar (τ x)).symm (a x)) s := by
  refine contDiffOn_linear_solution (fun x => (hstar (τ x)).toLinearMap.restrictScalars ℝ)
    (fun _ => hstar_smooth hτ hp contDiffOn_const)
    (fun _ _ => LinearEquiv.injective _) ?_
  simpa

lemma density_smooth {m : ℕ} (b : Fin m → E)
    {c : G → Ext E} (ha : ContDiffOn ℝ ∞ a s) (hc : ContDiffOn ℝ ∞ c s) :
    ContDiffOn ℝ ∞ (fun x => density (τ x) b (a x) (c x)) s := by
  simp only [density_def]
  exact post ((eval b).restrictScalars ℝ)
    ((post (rev.restrictScalars ℝ) (post bar.toLinearMap ha)).mul (hstar_smooth hτ hp hc))

lemma diracSymbol_smooth {ξ : G → E →L[ℝ] ℝ}
    (hξ : ContDiffOn ℝ ∞ ξ s) (ha : ContDiffOn ℝ ∞ a s) :
    ContDiffOn ℝ ∞ (fun x => diracSymbol (τ x) (ξ x) (a x)) s := by
  simp only [diracSymbol_def]
  have hl := post (ι.restrictScalars ℝ) ((contDiffOn_const (c := Complex.ofRealCLM)).clm_comp hξ)
  exact (contDiffOn_const (c := Complex.I)).smul ((hl.mul ha).sub
    (hstar_symm_smooth hτ hp (hl.mul (hstar_smooth hτ hp ha))))

end

/-- Local Dirac operator, defined on any function (junk value when undefined). -/
@[expose] def localDirac (τ a : E → Ext E) (x : E) : Ext E :=
  d a x - (hstar (τ x)).symm (d (fun y => hstar (τ y) (a y)) x)

section

variable {U : Set E} (ho : IsOpen U) {τ : E → Ext E}

omit [NormedSpace ℂ E] in
lemma smooth_d_family {s : Set (E × G)} (hs : IsOpen s) (a : G → E → Ext E)
    (ha : ContDiffOn ℝ ∞ (fun p => a p.2 p.1) s) :
    ContDiffOn ℝ ∞ (fun p => d (a p.2) p.1) s := by
  refine post (symbol.restrictScalars ℝ) (g := fun p : E × G => fderiv ℝ (a p.2) p.1) ?_
  intro p hp
  refine (ContDiffAt.fderiv (f := fun p : E × G => a p.2) (n := ∞)
    ?_ contDiffAt_fst (by simp)).contDiffWithinAt
  exact (ha.contDiffAt (hs.mem_nhds hp)).comp (p,p.1)
    (contDiffAt_snd.prodMk (contDiffAt_snd.comp _ contDiffAt_fst))

variable (hτ : ContDiffOn ℝ ∞ τ U) (hp : ∀ x ∈ U, Positive (τ x))
include ho hτ hp

lemma localDirac_smooth {s : Set G} (hs : IsOpen s) (a : G → E → Ext E)
    (ha : ContDiffOn ℝ ∞ (fun p => a p.2 p.1) (U ×ˢ s)) :
    ContDiffOn ℝ ∞ (fun p => localDirac τ (a p.2) p.1) (U ×ˢ s) := by
  have ht : ContDiffOn ℝ ∞ (fun p => τ p.1) (U ×ˢ s) :=
    hτ.comp contDiffOn_fst (fun _ hx => hx.1)
  have hp' : ∀ p ∈ U ×ˢ s, Positive (τ p.1) := fun _ hx => hp _ hx.1
  exact (smooth_d_family (ho.prod hs) a ha).sub (hstar_symm_smooth ht hp'
    (smooth_d_family (ho.prod hs) (fun t y => hstar (τ y) (a t y)) (hstar_smooth ht hp' ha)))

lemma localDirac_phase (ξ : E →L[ℝ] ℝ) {a b : E → Ext E}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ∀ y ∈ U, b y = wave ξ y • a y)
    (x : E) (hx : x ∈ U) :
    localDirac τ b x = wave ξ x • (diracSymbol (τ x) ξ (a x) + localDirac τ a x) := by
  let g := fun y => hstar (τ y) (a y)
  have hmem := ho.mem_nhds hx
  have hg : ContDiffOn ℝ ∞ g U := hstar_smooth hτ hp ha
  have h1 : b =ᶠ[𝓝 x] fun y => wave ξ y • a y :=
    Filter.eventually_of_mem hmem hb
  have h2 : (fun y => hstar (τ y) (b y)) =ᶠ[𝓝 x] fun y => wave ξ y • g y := by
    filter_upwards [hmem] with y hy
    rw [hb y hy, map_smul]
  have hw := wave_hasFDerivAt ξ x
  rw [localDirac, localDirac, d_congr h1, d_congr h2,
    d_smul hw.differentiableAt ((ha.contDiffAt hmem).differentiableAt (by simp)),
    d_smul hw.differentiableAt ((hg.contDiffAt hmem).differentiableAt (by simp)),
    hw.fderiv, diracSymbol_def]
  simp only [map_smul, smul_mul_assoc, map_add, g]
  module

end

omit [NormedSpace ℂ E] in
lemma rev_d {a : E → Ext E} {x : E} (ha : DifferentiableAt ℝ a x) :
    rev (d a x) = d (fun y => sign (rev (a y))) x := by
  let f := sign.toLinearMap.comp (rev (E := E))
  let b := finBasis ℝ E
  change rev (d a x) = d (fun y => f (a y)) x
  rw [d_eq b, d_eq b, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_post_linear f ha, rev_ι_mul, Ext.mul_ι]
  rfl

lemma extWeight_d {a : E → Ext E} {x : E} (ha : DifferentiableAt ℝ a x) :
    extWeight (d a x) - d (fun y => extWeight (a y)) x = d a x := by
  let b := finBasis ℝ E
  simp only [d_eq b, map_sum, fderiv_post_linear _ ha]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  let M := Algebra.lmul ℂ _ (ι (Cov.dual b i))
  have h := extWeight_lie M 1 (fun y k hk => add_comm 1 k ▸ (hasDeg_ι _).mul hk)
  rw [Int.cast_one, one_smul] at h
  exact LinearMap.congr_fun h _

end OAI.NumberTheory.Transcendence.Analytic.Kahler
