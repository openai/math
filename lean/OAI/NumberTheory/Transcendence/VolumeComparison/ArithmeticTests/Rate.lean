module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Test
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget

/-!
# Coefficient budgets: controlling eta and delta

*p-adic Schanuel* §8 (also used *Arithmetic estimates*).

In particular:

* At a common gate budget s, the `dilate n` budget for products
  of ≤ n has eta/delta at most n times those of s (n positive).
* The `swell` preprocessing that permits subsequent archimedean
  products without further slope increases has delta at most
  twice that for s plus geometric cost λ·geo/R
  (which tends to 0 with λ for fixed mesh etc.).
* `puff` for sums and block assembly, explicit overhead at ∞.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open Arith
open scoped BigOperators

variable {J K : Type} [Fintype J] [Field K] [NumberField K]
variable {e : J → ℕ+} {S : J → ℝ} {L R : ℝ}

namespace Puiseux.GrowthBudget

variable (s t : GrowthBudget K e)
variable {v : Option Nat.Primes} {σ : K →+* completedAt v}

@[simp] theorem pit_merge :
    (s.merge t).pit S = s.pit S + t.pit S :=
  depth_add_right ..

@[simp] theorem pit_dilate (n : ℕ) :
    (s.dilate n).pit S = n * s.pit S := by
  unfold pit
  rw [← depth_nsmul]
  rfl

@[simp] theorem pit_puff (c) : (s.puff c).pit S = s.pit S := rfl

@[simp] theorem pit_swell : s.swell.pit S = s.pit S := rfl

omit [Fintype J] in
@[simp] theorem good_puff (c A) :
    (s.puff c).Good S A v σ ↔ s.Good S A v σ := Iff.rfl

omit [Fintype J] in
@[simp] theorem good_dilate (n A) :
    (s.dilate n).Good S A v σ ↔ s.Good S A v σ := Iff.rfl

theorem eta_puff (c) : (s.puff c).eta L R S v σ =
    s.eta L R S v σ + if v = none then L * max c 0 / R else 0 := by
  rw [eta,eta,puff_b,puff_h]
  split <;> ring

theorem eta_swell : s.swell.eta L R S v σ =
    s.eta L R S v σ + if v = none then L * geo e 1 / R + ∑ j, 1 / S j else 0 := by
  rw [eta,eta]
  simp only [swell]
  split
  · simp only [add_div, Finset.sum_add_distrib]
    ring
  · simp

private theorem delta_eq_add {s t : GrowthBudget K e} (c : ℝ)
    (h : ∀ v σ, s.eta L R S v σ = t.eta L R S v σ + if v = none then c else 0) :
    s.delta L R S = t.delta L R S + c := by
  unfold delta
  simp only [h, Finset.expect_add_distrib,
    Finset.expect_const Finset.univ_nonempty]
  exact ((t.eta_summable ..).hasSum.add (hasSum_ite_eq _ _)).tsum_eq

theorem delta_puff (c) : (s.puff c).delta L R S =
    s.delta L R S + L * max c 0 / R := delta_eq_add _ (fun _ _ => eta_puff ..)

theorem delta_swell : s.swell.delta L R S =
    s.delta L R S + (L * geo e 1 / R + ∑ j, 1 / S j) := delta_eq_add _ (fun _ _ => eta_swell _)

variable (hL : 0 ≤ L) (hR : 0 ≤ R) (hS : 0 ≤ S)

section Merge
include hS

theorem eta_merge_le : (s.merge t).eta L R S v σ ≤
    s.eta L R S v σ + t.eta L R S v σ := by
  rw [eta,eta,eta,merge_b,merge_h,Pi.add_apply,Pi.add_apply,
    mul_add,add_div,add_add_add_comm (_ / R) (∑ _, _) (_ / R),
    ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
  rw [← add_div, Pi.sup_apply, Pi.sup_apply, Pi.sup_apply]
  refine div_le_div_of_nonneg_right ?_ (hS j)
  rw [add_add_add_comm (s.h _ _ _)]
  exact add_le_add (sup_le (le_add_of_nonneg_right (t.h_nonneg ..))
    (le_add_of_nonneg_left (s.h_nonneg ..)))
    (le_add_of_nonneg_right (by split <;> simp))

theorem delta_merge_le : (s.merge t).delta L R S ≤
    s.delta L R S + t.delta L R S := by
  unfold delta
  rw [← (s.eta_summable ..).tsum_add (t.eta_summable ..)]
  refine Summable.tsum_le_tsum (fun v => ?_) ((s.merge t).eta_summable ..)
    ((s.eta_summable ..).add (t.eta_summable ..))
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ => eta_merge_le s t hS

theorem eta_dilate_le {n : ℕ} (hn : 1 ≤ n) :
    (s.dilate n).eta L R S v σ ≤ n * s.eta L R S v σ := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [dilate_add, dilate_one, Nat.cast_succ, add_mul, one_mul]
    exact (eta_merge_le _ _ hS).trans (add_le_add ih le_rfl)

theorem delta_dilate_le {n : ℕ} (hn : 1 ≤ n) :
    (s.dilate n).delta L R S ≤ n * s.delta L R S := by
  induction n,hn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [dilate_add, dilate_one, Nat.cast_succ, add_mul, one_mul]
    exact (delta_merge_le _ _ hS).trans (add_le_add ih le_rfl)

end Merge

include hL hR hS

theorem depth_cost_le_eta {τ : K →+* completedAt none} :
    ∑ j, 1 / S j ≤ s.eta L R S none τ := by
  rw [eta, ite_eq_left rfl]
  refine le_add_of_nonneg_of_le
    (div_nonneg (mul_nonneg hL (s.b_nonneg ..)) hR) ?_
  exact Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (s.h_nonneg ..)) (hS j)

theorem depth_cost_le_delta :
    ∑ j, 1 / S j ≤ s.delta L R S :=
  (Finset.le_expect Finset.univ_nonempty (fun _ _ => s.depth_cost_le_eta hL hR hS)).trans
    (s.eta_le_delta hL hR hS)

theorem delta_swell_le :
    s.swell.delta L R S ≤ 2 * s.delta L R S + L * geo e 1 / R := by
  rw [delta_swell]
  linarith [s.depth_cost_le_delta hL hR hS]

variable {s t}

theorem eta_mono (hle : s ≤ t) : s.eta L R S v σ ≤ t.eta L R S v σ :=
  add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hle.2.1 v σ) hL) hR)
    (Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (add_le_add (hle.2.2 v σ j) le_rfl)
      (hS j))

theorem delta_mono (hle : s ≤ t) : s.delta L R S ≤ t.delta L R S :=
  Summable.tsum_le_tsum (fun _ => Finset.expect_le_expect fun _ _ => eta_mono hL hR hS hle)
    (s.eta_summable ..) (t.eta_summable ..)

theorem eta_sup_le : (s ⊔ t).eta L R S v σ ≤
    s.eta L R S v σ + t.eta L R S v σ :=
  (eta_mono hL hR hS (sup_le (left_le_merge ..) (right_le_merge ..))).trans
    (eta_merge_le _ _ hS)

theorem delta_sup_le : (s ⊔ t).delta L R S ≤
    s.delta L R S + t.delta L R S :=
  (delta_mono hL hR hS (sup_le (left_le_merge ..) (right_le_merge ..))).trans
    (delta_merge_le _ _ hS)

end Puiseux.GrowthBudget

namespace Test
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {d : Level} {N N' : ℝ} {M : PortLayout} {Y : Finset ℝ} {Q C : Type}
  [Fintype C] {T : Test M Y Q C J K}

omit [NumberField K] in
theorem Format.mono (h : T.Format d N) (le : N ≤ N') : T.Format d N' where
  one := h.one.trans le
  vars := h.vars.trans le
  cols := h.cols.trans le
  flags := h.flags.trans le
  rad := h.rad.trans (mul_le_mul_of_nonneg_left le (mul_nonneg d.lam_pos.le d.k_pos.le))
  flag_rad y hy := (h.flag_rad y hy).trans
    (mul_le_mul_of_nonneg_left le (mul_nonneg d.lam_pos.le d.k_pos.le))
  dim := h.dim.trans (mul_le_mul_of_nonneg_left le (sq_nonneg _))
  scores c := (h.scores c).trans (mul_le_mul_of_nonneg_left le d.R_pos.le)

variable {s t : Puiseux.GrowthBudget K e}

theorem Ready.mono (h : T.Ready d N S s) (le : N ≤ N') : T.Ready d N' S s :=
  ⟨h.toFormat.mono le, h.depth, h.pit.trans (mul_le_mul_of_nonneg_left le d.R_pos.le), h.full⟩

theorem Ready.up (h : T.Ready d N S s) (le : s ≤ t)
    (hp : d.lam * t.pit S ≤ d.R * N) :
    T.Ready d N S t :=
  ⟨h.toFormat, h.depth, hp, fun i c => (h.full i c).up le⟩

end Test

end OAI.NumberTheory.Transcendence.VolumeComparison
