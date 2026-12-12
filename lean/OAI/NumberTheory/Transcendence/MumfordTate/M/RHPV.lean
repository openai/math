module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Space
public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHRadial
public import Mathlib.Analysis.Meromorphic.Basic
import OAI.NumberTheory.Transcendence.Shared.Liouville
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# A ring of multivalued functions

Setup for paper 1 measurements. We consider algebras of multivalued
functions on a punctured plane; they are to be analytic and of moderate
growth (on chosen branches), derivative-stable and rational at a
rational basepoint. In such an algebra a single-valued function, after
multiplication by a high enough power of the denominator of the line,
is given by a rational polynomial (`PV.cleared`).
-/

@[expose] public section
noncomputable section

open Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.RH

open Curves

/-- Routes of analytic continuation on the punctured plane. -/
structure Route (B : L.Base) where
  x : B.plane
  path : πpath B.anchor x

variable {B : L.Base}

namespace Route

abbrev z (r : Route B) : ℂ := r.x

/-- Basepoint route. -/
abbrev base : Route B := ⟨_, .refl _⟩

/-- Route followed by a direct continuation. -/
def near (r : Route B) (w : ℂ) : Route B :=
  ⟨toU _ w, r.path.trans (direct _ _)⟩

@[simp] lemma near_self (r : Route B) : r.near r.z = r := by
  rw [near, toU_coe r.x, direct_refl, Path.Homotopic.Quotient.trans_refl]

lemma eventually_z_near (r : Route B) : ∀ᶠ w in 𝓝 r.z, (r.near w).z = w :=
  eventually_coe_toU r.x

end Route

/-- Evaluation of rational polynomials. -/
abbrev evQ (z : ℂ) : ℚ[X] →+* ℂ := eval₂RingHom (algebraMap ℚ ℂ) z

lemma evQ_eq (z : ℂ) (p : ℚ[X]) : evQ z p = (p.map (algebraMap ℚ ℂ)).eval z :=
  (eval_map ..).symm

lemma pole_iff (z : ℂ) : z ∈ B.poles ↔ evQ z B.line.d = 0 :=
  B.line.mem_poles ..

lemma plane_iff (z : ℂ) : z ∈ B.plane ↔ evQ z B.line.d ≠ 0 :=
  not_congr (pole_iff z)

namespace Route

/-- Evaluation at a route endpoint. -/
abbrev ev (r : Route B) := evQ r.z

/-- Denominator value, nonvanishing. -/
abbrev d (r : Route B) := r.ev B.line.d

theorem d_ne (r : Route B) : r.d ≠ 0 :=
  (plane_iff _).mp r.x.prop

end Route

/-- Single-valued. -/
def Single {E : Type*} (f : Route B → E) : Prop :=
  ∀ r s : Route B, r.z = s.z → f r = f s

/-- Derivative along analytic continuations. -/
def HasD {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E] (f f' : Route B → E) : Prop :=
  ∀ r : Route B, HasDerivAt (fun w => f (r.near w)) (f' r) r.z

namespace HasD

theorem eval (p : ℂ[X]) :
    HasD (B := B) (fun r => p.eval r.z) (fun r => (derivative p).eval r.z) :=
  fun r => (p.hasDerivAt _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (p.eval ·) e)

theorem ev (p : ℚ[X]) :
    HasD (B := B) (fun r => r.ev p) (fun r => r.ev (derivative p)) :=
  fun r => (p.hasDerivAt_aeval _).congr_of_eventuallyEq
    (r.eventually_z_near.mono fun _ e => congrArg (fun z => evQ z p) e)

end HasD

/-- Ring properties used for single-valued descent. -/
structure PV (S : Subalgebra ℚ (Route B → ℂ)) : Prop where
  poly (p : ℚ[X]) : (fun r => r.ev p) ∈ S
  rat : ∀ f ∈ S, f .base ∈ Set.range (algebraMap ℚ ℂ)
  diff : ∀ f ∈ S, ∃ g ∈ S, HasD f g
  growth : ∀ a ∈ B.poles, ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] a, (s z).z = z) ∧
    ∀ f ∈ S, Moderate (fun z => f (s z)) a
  growthInv : ∃ s : ℂ → Route B, (∀ᶠ z in 𝓝[≠] (0 : ℂ), (s z).z = z⁻¹) ∧
    ∀ f ∈ S, Moderate (fun z => f (s z)) 0

namespace PV

variable {S : Subalgebra ℚ (Route B → ℂ)} (h : PV S)
include h

/-- Polynomial descent by Taylor expansion at the basepoint. -/
theorem rational {p : ℂ[X]} (hp : (fun r => p.eval r.z) ∈ S) :
    ∃ q : ℚ[X], q.map (algebraMap ℚ ℂ) = p := by
  have hd (n : ℕ) : (fun r => (derivative^[n] p).eval r.z) ∈ S := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      obtain ⟨g, hg, hg'⟩ := h.diff _ ih
      have e := funext fun r => (hg' r).unique (HasD.eval _ r)
      rw [e] at hg
      simpa only [Function.iterate_succ_apply'] using hg
  let b := algebraMap ℚ ℂ B.a
  have lift : taylor b p ∈ Polynomial.lifts (algebraMap ℚ ℂ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [taylor_coeff]
    obtain ⟨c, hc⟩ := h.rat _ (hd n)
    change algebraMap ℚ ℂ c = (evalRingHom b) (derivative^[n] p) at hc
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, map_nsmul] at hc
    refine ⟨c / n.factorial, ?_⟩
    rw [map_div₀, hc, map_natCast, nsmul_eq_mul, mul_div_cancel_left₀]
    · rfl
    exact_mod_cast n.factorial_ne_zero
  obtain ⟨q, hq⟩ := (lifts_iff_set_range _).mp lift
  refine ⟨taylor (-B.a) q, ?_⟩
  rw [map_taylor, hq, taylor_taylor, map_neg, neg_add_cancel]
  simp

open Asymptotics Bornology

omit h in
private lemma pole_extend {a : ℂ} {d f : ℂ → ℂ}
    (hd : DifferentiableAt ℂ d a) (h0 : d a = 0) (hf : Moderate f a) :
    ∀ᶠ n : ℕ in atTop, DifferentiableAt ℂ (fun z => d z ^ n * f z) a := by
  have dd : d =O[𝓝[≠] a] (· - a) := by
    simpa only [h0, sub_zero] using hd.hasDerivAt.isBigO_sub.mono
      (nhdsWithin_le_nhds (a := a) (s := {a}ᶜ))
  rw [← map_add_atTop_eq_nat 2, eventually_map]
  filter_upwards [hf.eventually] with n hn
  let F := fun z => d z ^ (n + 2) * f z
  have F0 : F a = 0 := by simp [F, h0]
  have sf : slope F a =O[𝓝[≠] a] (· - a) := by
    refine ((isBigO_refl (fun z => (z - a)⁻¹) _).mul
      ((dd.pow (n + 2)).mul hn)).congr' ?_ ?_
    · exact Eventually.of_forall fun z => by
        rw [slope_def_module, F0, sub_zero, smul_eq_mul]
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have := sub_ne_zero.mpr hz
      rw [add_comm n, pow_add, mul_assoc _ ((z - a)^n), ← mul_pow, mul_inv_cancel₀ this,
        one_pow, mul_one, sq, inv_mul_cancel_left₀ this]
  refine (hasDerivAt_iff_tendsto_slope.mpr (sf.trans_tendsto ?_)).differentiableAt
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds
    (s := {a}ᶜ) (a := a) tendsto_id).sub_const a

/-- Single-valued functions descend. -/
theorem cleared {f : Route B → ℂ} (hf : f ∈ S) (hs : Single f) :
    ∀ᶠ n : ℕ in atTop, ∃ q : ℚ[X], ∀ r : Route B, r.ev q = r.d ^ n * f r := by
  let f0 (z : ℂ) := f ((Route.base (B := B)).near z)
  have f0_eq (r : Route B) : f0 r.z = f r := hs _ _ (coe_toU r.x.prop)
  let d (z : ℂ) := evQ z B.line.d
  have dd (z : ℂ) : DifferentiableAt ℂ d z :=
    (B.line.d.hasDerivAt_aeval z).differentiableAt
  let G (n : ℕ) (z : ℂ) := d z ^ n * f0 z
  have Gz (n) (r : Route B) : G n r.z = r.d ^ n * f r :=
    congrArg (_ * ·) (f0_eq r)
  have aux : ∀ᶠ n in atTop, ∀ a ∈ B.poles, DifferentiableAt ℂ (G n) a := by
    refine (eventually_all_finite B.poles.finite_toSet).mpr fun a ha => ?_
    obtain ⟨s, he, hm⟩ := h.growth a ha
    exact pole_extend (dd a) ((pole_iff _).mp ha)
      ((hm f hf).congr (he.mono fun z hz => ((f0_eq (s z)).symm.trans (congrArg f0 hz))))
  filter_upwards [aux] with n hn
  have hG : (fun r => G n r.z) ∈ S := by
    simp_rw [Gz]
    exact S.mul_mem (S.pow_mem (h.poly _) n) hf
  have ent : Differentiable ℂ (G n) := by
    intro z
    by_cases hz : z ∈ B.poles
    · exact hn z hz
    let r : Route B := ⟨⟨z, hz⟩, direct _ _⟩
    obtain ⟨_, _, h'⟩ := h.diff _ hG
    exact ((h' r).congr_of_eventuallyEq
      (r.eventually_z_near.mono fun _ e => congrArg (G n) e.symm)).differentiableAt
  obtain ⟨s, he, hm⟩ := h.growthInv
  have inv : Moderate (fun z => G n z⁻¹) 0 :=
    (hm _ hG).congr (he.mono fun _ e => congrArg (G n) e)
  obtain ⟨k, hk⟩ := inv
  have big : G n =O[cobounded ℂ] (· ^ k) := by
    simpa only [Function.comp_def, inv_inv, sub_zero] using
      hk.comp_tendsto tendsto_inv₀_cobounded'
  obtain ⟨p, -, hp⟩ := ent.exists_polynomial_of_isBigO big
  simp_rw [hp] at hG
  obtain ⟨q, hq⟩ := h.rational hG
  exact ⟨q, fun r => by rw [Route.ev, evQ_eq, hq, ← hp, Gz]⟩

end PV

open Asymptotics in
theorem Moderate.of_meromorphicAt {a : ℂ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f : ℂ → E} (h : MeromorphicAt f a) : Moderate f a := by
  obtain ⟨n, hn⟩ := h
  have hb := ((hn.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))).isBigO_one ℂ)
  refine ⟨n, ((isBigO_refl (fun z => (z - a)⁻¹ ^ n) _).smul hb).congr' ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [inv_pow, inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr hz))]
  exact Eventually.of_forall fun _ => mul_one _

lemma meromorphic_evQ {a : ℂ} {f : ℂ → ℂ}
    (hf : MeromorphicAt f a) (p : ℚ[X]) :
    MeromorphicAt (fun z => evQ (f z) p) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [map_add]; exact hp.add hq
  | monomial n c =>
    simp_rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp only [evQ, coe_eval₂RingHom, eval₂_C, eval₂_X]
    exact (MeromorphicAt.const _ _).mul (hf.pow _)

lemma ev_base (p : ℚ[X]) :
    (Route.base (B := B)).ev p = algebraMap ℚ ℂ (p.eval B.a) := by
  rw [← eval₂_at_apply]
  rfl

/-- Algebra generated by coordinate, reciprocal denominator, and a given set. -/
def generated (s : Set (Route B → ℂ)) : Subalgebra ℚ (Route B → ℂ) :=
  Algebra.adjoin ℚ (insert (fun r => r.d⁻¹)
    ((Set.range fun p => fun r => r.ev p) ∪ s))

namespace generated

variable (s : Set (Route B → ℂ))

lemma mem {f : Route B → ℂ} (hf : f ∈ s) : f ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inr hf))

lemma poly (p : ℚ[X]) : (fun r => r.ev p) ∈ generated s :=
  Algebra.subset_adjoin (.inr (.inl ⟨p, rfl⟩))

lemma denom : (fun r => r.d⁻¹) ∈ generated s :=
  Algebra.subset_adjoin (.inl rfl)

lemma rat (h : ∀ f ∈ s, f .base ∈ Set.range (algebraMap ℚ ℂ)) :
    ∀ f ∈ generated s, f .base ∈ Set.range (algebraMap ℚ ℂ) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · exact ⟨_, (map_inv₀ ..).trans (congrArg Inv.inv (ev_base _).symm)⟩
    · exact ⟨_, (ev_base _).symm⟩
    exact h f hf
  | algebraMap c => exact ⟨c, rfl⟩
  | add f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.add_mem hf hg
  | mul f g _ _ hf hg => exact (algebraMap ℚ ℂ).range.mul_mem hf hg

lemma diff (h : ∀ f ∈ s, ∃ g ∈ generated s, HasD f g) :
    ∀ f ∈ generated s, ∃ g ∈ generated s, HasD f g := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · refine ⟨_, (generated s).mul_mem ((generated s).neg_mem
        (poly s (derivative B.line.d))) ((generated s).pow_mem (denom s) 2), fun r => ?_⟩
      have k := (HasD.ev B.line.d r).inv (r.near r.z).d_ne
      rw [r.near_self, div_eq_mul_inv, ← inv_pow] at k
      exact k
    · exact ⟨_, poly s _, HasD.ev _⟩
    exact h _ hf
  | algebraMap c =>
    exact ⟨0, (generated s).zero_mem, fun _ => hasDerivAt_const _ _⟩
  | add f g _ _ hf hg =>
    obtain ⟨_, hf', hf''⟩ := hf
    obtain ⟨_, hg', hg''⟩ := hg
    exact ⟨_, (generated s).add_mem hf' hg', fun r => (hf'' r).add (hg'' r)⟩
  | mul f g h1 h2 hf hg =>
    obtain ⟨_, hf', hf''⟩ := hf
    obtain ⟨_, hg', hg''⟩ := hg
    refine ⟨_, (generated s).add_mem ((generated s).mul_mem hf' h2)
      ((generated s).mul_mem h1 hg'), fun r => ?_⟩
    have k := (hf'' r).mul (hg'' r)
    rw [r.near_self] at k
    exact k

lemma growth {a : ℂ} {t : ℂ → Route B} (ht : MeromorphicAt (fun z => (t z).z) a)
    (h : ∀ f ∈ s, Moderate (fun z => f (t z)) a) :
    ∀ f ∈ generated s, Moderate (fun z => f (t z)) a := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    rcases hf with rfl | (⟨p, rfl⟩ | hf)
    · exact .of_meromorphicAt (meromorphic_evQ ht _).inv
    · exact .of_meromorphicAt (meromorphic_evQ ht _)
    exact h f hf
  | algebraMap c => exact .const _
  | add _ _ _ _ hf hg => exact hf.add hg
  | mul _ _ _ _ hf hg => exact hf.mul hg

end generated

lemma cofinite_plane (B : L.Base) : ∀ᶠ z in cofinite, z ∈ B.plane :=
  mem_cofinite.mpr (by simpa only [Set.ofPred_mem_eq, L.Base.plane, U, compl_compl]
    using B.poles.finite_toSet)

lemma simple_pole {a : ℂ} (ha : a ∈ B.poles) : evQ a (derivative B.line.d) ≠ 0 :=
  B.sep.aeval_derivative_ne_zero ((pole_iff _).mp ha)

lemma cofinite_evQ_ne {p : ℚ[X]} (hp : p ≠ 0) :
    ∀ᶠ z in cofinite, evQ z p ≠ 0 :=
  mem_cofinite.mpr (by
    by_contra hinf
    exact Polynomial.map_ne_zero hp (eq_zero_of_infinite_isRoot
      (p.map (algebraMap ℚ ℂ)) ((show Set.Infinite _ from hinf).mono fun z hz =>
        (evQ_eq z p).symm.trans (not_not.mp hz))))

lemma eq_of_routes (B : L.Base) {p q : ℚ[X]} (h : ∀ r : Route B, r.ev p = r.ev q) :
    p = q := by
  by_contra he
  obtain ⟨z, hz, hz'⟩ := ((cofinite_plane B).and (cofinite_evQ_ne (sub_ne_zero.mpr he))).exists
  rw [map_sub] at hz'
  exact hz' (sub_eq_zero.mpr (h ⟨⟨z, hz⟩, direct _ _⟩))

/-- Evaluation in line coordinate ring. -/
abbrev Route.evR (r : Route B) : B.line.R →+* ℂ :=
  (B.line.eval (algebraMap ℚ ℂ) r.z r.d_ne.isUnit).toRingHom

lemma Route.evR_poly (r : Route B) (p : ℚ[X]) :
    r.evR (algebraMap ℚ[X] B.line.R p) = r.ev p := by
  erw [evR, Sol.coe_toRingHom, Line.sol_poly, Line.eval_t]
  rfl

lemma meromorphic_evR {a : ℂ} {t : ℂ → Route B}
    (ht : MeromorphicAt (fun z => (t z).z) a) (p : B.line.R) :
    MeromorphicAt (fun z => (t z).evR p) a := by
  obtain ⟨n, q, h⟩ := IsLocalization.Away.surj B.line.d p
  refine ((meromorphic_evQ ht q).div ((meromorphic_evQ ht B.line.d).pow n)).congr
    (Eventually.of_forall fun z => ?_)
  have e := congrArg (t z).evR h
  rw [map_mul, map_pow, Route.evR_poly, Route.evR_poly] at e
  exact (div_eq_of_eq_mul (pow_ne_zero n (t z).d_ne) e.symm)

end OAI.NumberTheory.Transcendence.MumfordTate.M.RH
