module

public import OAI.CategoryTheory.Langlands.Reduction
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.LWindow
import OAI.NumberTheory.Langlands.Length.WinLength

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open scoped Ac
open Filter Topology

set_option autoImplicit false

universe u

variable [GenericKit.{u}] {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {A B : FB C} (f : Mor A B)

private theorem kernel_growth :
    Tendsto (fun d => rk ((win d).map f).ker / d) atTop
      (𝓝 (rk ((gen C).map f).ker)) := by
  have h := (tendsto_const_nhds (x := len (FG C) (gen C A))).sub (tendsto_gen_rank f)
  rw [sub_eq_iff_eq_add.mpr ((len (FG C)).ker_add_rk ((gen C).map f)).symm] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [len_gen]
  have k := (len C).ker_add_rk ((win d).map f)
  rw [(len C).win_eq, max_eq_left hd.le] at k
  change _ = (len C).sb _ / d
  field_simp
  linarith

private theorem upper {d : ℝ} (hd : 0 < d) (S : Sb (win d A))
    (h : ∀ e (he : d < e), S ≤ (down A he.le).push ((win e).map f).ker) :
    rk S ≤ d * rk ((gen C).map f).ker := by
  let K e := ((win e).map f).ker
  have grow (n : ℕ) (hn : 0 < n) : (n:ℝ) * rk S ≤ rk (K ((n:ℝ) * d)) := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [show (Nat.succ 0 : ℕ) = 1 from rfl, Nat.cast_one, one_mul, one_mul]
      apply rk_mono
      obtain ⟨e,he⟩ := exists_gt d
      apply (h e he).trans
      rw [Mor.push_le_iff]
      unfold K
      rw [← Mor.ker_seq, down_nat, Mor.ker_seq]
      exact (Mor.pull_mono _) bot_le
    | succ n hn ih =>
      let a := (n:ℝ)*d
      let e := d+a
      have de : d < e := lt_add_of_pos_right _ (by unfold a; positivity)
      have ae : a ≤ e := le_add_of_nonneg_left hd.le
      rw [Nat.cast_succ, add_comm (n:ℝ), add_mul, one_mul, add_mul, one_mul]
      refine le_trans (add_le_add (rk_mono (h e de)) ih) ?_
      apply le_trans _ ((len C).sb_push_add (down A de.le) (K e)).le
      refine add_le_add le_rfl ?_
      change (len C).sb (K a) ≤ _
      rw [← (len C).sb_push_monic (monic_up A ae)]
      apply (len C).sb_mono
      refine le_inf ?_ ((Mor.push_le_range ..).trans
        (short_up_down A de.le ae rfl).exact.range.le)

      unfold K
      rw [Mor.push_le_iff, ← Mor.ker_seq, up_nat, Mor.ker_seq]
      exact (Mor.pull_mono _) bot_le
  apply ge_of_tendsto (((kernel_growth f).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd)).const_mul d)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change rk S ≤ d * (rk (K ((n:ℝ) * d)) / _)
  field_simp
  rw [mul_comm]
  exact grow n hn

/-- `solves:kernel`: strict reduction is intersection of reductions from longer
windows. -/
theorem intersection {d : ℝ} (hd : 0 < d) (S : Sb (win d A)) :
    S ≤ genRed d ((gen C).map f).ker ↔
      ∀ e (he : d < e), S ≤ (down A he.le).push ((win e).map f).ker := by
  let R := genRed d ((gen C).map f).ker
  have lo e (he : d < e) : R ≤ (down A he.le).push ((win e).map f).ker := by
    rw [show R = _ from (genRed_down _ he.le).symm]
    apply Mor.push_mono
    have k := genRed_le_pull e ⊥ f
    rw [genRed_bot] at k
    exact k
  refine ⟨fun h e he => h.trans (lo e he), fun h => ?_⟩
  have k := upper f hd (R ⊔ S) fun e he => sup_le (lo e he) (h e he)
  have r : rk (R ⊔ S) ≤ rk R := by
    simpa only [R, rk_genRed, max_eq_left hd.le] using k
  rcases (le_sup_left (a := R) (b := S)).eq_or_lt with e|e
  · exact sup_eq_left.mp e.symm
  · exact False.elim ((rk_strictMono e).not_ge r)

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
