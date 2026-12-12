module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Setting
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Lifting over a punctured disk after a power substitution

Over the logarithmic cover, each point in a fiber extends to a section. After
a power substitution the sections descend to the punctured disk.

Part of the descent argument adapts Mathlib's `Analysis.Complex.Periodic`.

Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux

open LaurentSeries Function Topology
open Periodic
open scoped Real

variable {r : ℝ}

def sector (r : ℝ) : Set ℂ := {z | ‖q z‖ < r}

def threshold (r : ℝ) : ℝ := Real.log r / (-2 * π)

lemma mem_sector_iff (hr : 0 < r) (z : ℂ) :
    z ∈ sector r ↔ threshold r < z.im := by
  have : -2 * π ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  rw [← norm_qParam_lt_iff zero_lt_one, div_one, threshold, mul_div_cancel₀ _ this,
    Real.exp_log hr]
  change ‖q z‖ < _ ↔ _
  rw [q_eq]

lemma sector_open : IsOpen (sector r) :=
  isOpen_lt continuous_q.norm continuous_const

lemma sector_convex (hr : 0 < r) : Convex ℝ (sector r) := by
  rw [show sector r = _ from Set.ext (mem_sector_iff hr)]
  exact convex_halfSpace_im_gt _

lemma sector_nonempty (hr : 0 < r) : (sector r).Nonempty :=
  ⟨⟨0, threshold r + 1⟩, (mem_sector_iff hr _).mpr (lt_add_one _)⟩

lemma sector_simplyConnected (hr : 0 < r) : SimplyConnectedSpace (sector r) := by
  have := (sector_convex hr).contractibleSpace (sector_nonempty hr)
  infer_instance

instance : LocallyPathConnectedSpace (sector r) := sector_open.locallyPathConnectedSpace

/-- Map to the punctured disk. -/
def lid : C(sector r, punctured r) where
  toFun z := ⟨q z, q_ne _, z.2⟩
  continuous_toFun := (continuous_q.comp continuous_subtype_val).subtype_mk _

def skyStep : C(sector r, sector r) where
  toFun z := ⟨z + 1, by change ‖q _‖ < _; rw [q_add_one]; exact z.2⟩

lemma lid_skyStep (z : sector r) : lid (skyStep z) = lid z := Subtype.ext (q_add_one _)

lemma coe_skyStep_iterate (z : sector r) (n : ℕ) :
    (skyStep^[n] z : ℂ) = z + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', Nat.cast_succ, ← add_assoc, ← ih]; rfl

lemma surj_lid : Surjective (lid (r := r)) := by
  rintro ⟨z,h,k⟩
  have eq : q (invQParam 1 z) = z := q_eq.symm ▸ qParam_right_inv one_ne_zero h
  exact ⟨⟨_,show ‖q _‖ < _ from eq.symm ▸ k⟩, Subtype.ext eq⟩

lemma isOpenMap_q : IsOpenMap q :=
  Complex.isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ (by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)).isOpenMap

lemma isOpenMap_lid : IsOpenMap (lid (r := r)) :=
  (isOpenMap_q.domRestrict sector_open).subtype_mk _

lemma isQuotientMap_lid : IsQuotientMap (lid (r := r)) :=
  isOpenMap_lid.isQuotientMap lid.continuous surj_lid

lemma descends {E : Type*} (f : sector r → E) (hs : ∀ z, f (skyStep z) = f z)
    (z w : sector r) (e : lid z = lid w) : f z = f w := by
  classical
  let g (u : ℂ) := if h : u ∈ sector r then f ⟨u, h⟩ else f z
  have hp : Periodic g ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    intro u
    have m : u + 1 ∈ sector r ↔ u ∈ sector r := by
      change ‖q _‖ < _ ↔ _
      rw [q_add_one]
      rfl
    by_cases h : u ∈ sector r
    · unfold g; rw [dite_eq_left (m.mpr h), dite_eq_left h]
      exact hs ⟨u, h⟩
    · unfold g; rw [dite_eq_right (mt m.mp h), dite_eq_right h]
  have tv (u : sector r) : g (invQParam 1 (lid u)) = f u := by
    obtain ⟨m, he⟩ := qParam_left_inv_mod_period one_ne_zero (u : ℂ)
    change g (invQParam 1 (q ↑u)) = _
    rw [q_eq, he, hp.int_mul m]; unfold g; rw [dite_eq_left u.2]
  rw [← tv, ← tv, e]

def rootRad (r : ℝ) (e : ℕ+) : ℝ := r ^ ((e : ℕ) : ℝ)⁻¹

lemma rootRad_pos (hr : 0 < r) (e : ℕ+) : 0 < rootRad r e := Real.rpow_pos_of_pos hr _

lemma norm_lt_rootRad (hr : 0 < r) (e : ℕ+) (w : ℂ) :
    ‖w‖ < rootRad r e ↔ ‖w ^ (e : ℕ)‖ < r := by
  rw [rootRad, Real.lt_rpow_inv_iff_of_pos (norm_nonneg _) hr.le (Nat.cast_pos.mpr e.pos),
    Real.rpow_natCast, norm_pow]

lemma punctured_q_div (e : ℕ+) {z : ℂ} (hz : ‖q z‖ < r) :
    q (z / (e : ℕ)) ∈ punctured (rootRad r e) :=
  ⟨q_ne _, (norm_lt_rootRad ((norm_nonneg _).trans_lt hz) e _).mpr
    (by rwa [q_div_pow])⟩

def radPow (hr : 0 < r) (e : ℕ+) : C(punctured (rootRad r e), punctured r) where
  toFun w := ⟨w ^ (e : ℕ), pow_ne_zero _ w.2.1, (norm_lt_rootRad hr e _).mp w.2.2⟩

lemma q_mul_nat (z : ℂ) (n : ℕ) : q (z * n) = q z ^ n := by
  rw [q, q, ← Complex.exp_nat_mul, ← mul_assoc, mul_comm _ (n : ℂ)]

def scale (hr : 0 < r) (e : ℕ+) : C(sector (rootRad r e), sector r) where
  toFun z := ⟨z * (e : ℕ), by
    change ‖q _‖ < _
    rw [q_mul_nat, ← norm_lt_rootRad hr]
    exact z.2⟩

lemma lid_scale (hr : 0 < r) (e : ℕ+) (z : sector (rootRad r e)) :
    lid (scale hr e z) = radPow hr e (lid z) := Subtype.ext (q_mul_nat ..)

lemma scale_step (hr : 0 < r) (e : ℕ+) (z : sector (rootRad r e)) :
    scale hr e (skyStep z) = skyStep^[(e : ℕ)] (scale hr e z) := by
  ext1
  rw [coe_skyStep_iterate]
  change (_ + 1) * _ = _ * _ + _
  rw [add_mul, one_mul]

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
variable {p : B → A}

/-- Lifting after a power substitution. -/
lemma lifts_after_pow (hp : IsCoveringMap p) (hf : ∀ a, (p ⁻¹' {a}).Finite)
    (hr : 0 < r) (u : C(punctured r, A)) :
    ∃ e : ℕ+, ∀ w b, p b = u (radPow hr e w) →
      ∃ g : C(punctured (rootRad r e), B), g w = b ∧ ∀ t, p (g t) = u (radPow hr e t) := by
  have := sector_simplyConnected hr

  let L := {f : C(sector r, B) // p ∘ f = u.comp lid}
  have unique (z : sector r) : Injective (fun x : L => x.val z) := by
    intro x y h
    exact Subtype.ext (DFunLike.coe_injective (hp.eq_of_comp_eq x.val.continuous y.val.continuous
      (x.prop.trans y.prop.symm) z h))
  let z₀ : sector r := Classical.ofNonempty

  have fin : Finite L := by
    have := (hf (u (lid z₀))).to_subtype
    exact Finite.of_injective
      (fun x : L => (⟨x.val z₀, congrFun x.prop z₀⟩ : p ⁻¹' {u (lid z₀)}))
      (fun _ _ h => unique z₀ (congrArg Subtype.val h))
  let := Fintype.ofFinite L
  let e : ℕ+ := ⟨_, Nat.factorial_pos (Fintype.card L)⟩

  let σ (x : L) : L := ⟨x.val.comp skyStep, funext fun z =>
    (congrFun x.prop (skyStep z)).trans (congrArg u (lid_skyStep z))⟩
  have period : σ^[(e : ℕ)] = id := injective_iff_iterate_factorial_card_eq_id.mp fun _ _ h =>
    unique (skyStep z₀) (congrArg (fun x : L => x.val z₀) h)
  have it (x : L) (n : ℕ) (z) : x.val (skyStep^[n] z) = (σ^[n] x).val z := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, ih, iterate_succ_apply']; rfl

  refine ⟨e, fun w b h => ?_⟩
  obtain ⟨z, rfl⟩ := surj_lid w
  rw [← lid_scale] at h
  obtain ⟨f, fx, fp⟩ := (hp.existsUnique_continuousMap_lifts (u.comp lid)
    (scale hr e z) b h).exists
  let F := f.comp (scale hr e)

  have st y : F (skyStep y) = F y := by
    rw [ContinuousMap.comp_apply, scale_step]
    exact (it ⟨f, fp⟩ _ _).trans (by rw [period]; rfl)
  have d : FactorsThrough F lid := fun _ _ => descends F st _ _
  let g := isQuotientMap_lid.lift F d
  have eq y : g (lid y) = F y := DFunLike.congr_fun (isQuotientMap_lid.lift_comp F d) _
  refine ⟨g, (eq z).trans fx, fun t => ?_⟩
  obtain ⟨y, rfl⟩ := surj_lid t
  rw [eq, ← lid_scale]
  exact congrFun fp _

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux
