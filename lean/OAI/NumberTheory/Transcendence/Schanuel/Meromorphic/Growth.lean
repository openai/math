module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MatrixBounds
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Cauchy

/-! # Global growth of sheetTransport -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves PowerSeries Real Metric

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

variable {H J B : ℝ}

lemma Core.seg {z w : ℂ} (h : Core L H z) (hw : dist w z ≤ exp (-(H+1))) :
    segment ℝ z w ⊆ Base L :=
  ((convex_ball z _).segment_subset (mem_ball_self (exp_pos _))
    (hw.trans_lt (exp_lt_exp.mpr (by linarith)))).trans h.ball

lemma core_compact_pt (A : Cover L) (J : ℝ) :
    IsCompact {x : A.Pt (algebraMap k ℂ) | Core L J (A.z x)} := by
  have h : IsCompact {z : Base L | Core L J z} := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    convert Core.compact L J using 1
    ext
    exact ⟨by rintro ⟨y,hy,rfl⟩; exact hy, fun hz => ⟨⟨_,Core.mem hz⟩,hz,rfl⟩⟩
  exact (A.isProperMap_proj _).isCompact_preimage h

namespace Build

lemma le_exp (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

lemma cap (J : ℝ) {ι : Type*} [Fintype ι] (basis : ι → A) :
    ∃ B, 0 ≤ B ∧ ∀ x : A.Pt (algebraMap k ℂ), Core L J (A.z x) →
      ∀ i, ‖x (basis i)‖ ≤ exp B := by
  obtain ⟨B,h⟩ := (core_compact_pt A J).exists_bound_of_continuousOn
    (continuous_pi fun i => Sol.continuous_apply (basis i)).continuousOn
  exact ⟨max B 0, le_max_right .., fun x hx i => (norm_le_pi_norm (fun i => x (basis i)) i).trans
    ((h x hx).trans ((le_max_left ..).trans (le_exp _)))⟩

lemma double {x : ℝ} : exp x + exp x ≤ exp (x+1) := by
  rw [← mul_two, exp_add]
  gcongr
  linarith [add_one_le_exp 1]

lemma dist_exp {z w : ℂ} {x : ℝ} (hz : ‖z‖ ≤ exp x) (hw : ‖w‖ ≤ exp x) :
    dist z w ≤ exp (x+1) := by
  rw [dist_eq_norm]
  exact (norm_sub_le ..).trans ((add_le_add hz hw).trans double)

lemma norm_slot (p : Point A Z) (x : p.Sheets) (b : A) (q : ℂ)
    (hH : 0 ≤ H) (hp : Core L H p.z) (hq : ‖q‖ ≤ exp H)
    (hc : ∀ y : A.Pt (algebraMap k ℂ), Core L (H+1) (A.z y) → ‖y b‖ ≤ exp B)
    (j r : ℕ) :
    ‖slot x.val b q j r‖ ≤ exp (B + j*(H+1+1) + r*(H+1)) := by
  have h : Disk p.z (H+1) (B + j*(H+1+1)) (fun z => Ride p x z b * (z-q)^j) := by
    intro z hz
    have hw := hp.near hH hz
    refine ⟨(analytic_ride p x b (hp.seg hz)).mul (by fun_prop), ?_⟩
    rw [norm_mul, norm_pow, ← dist_eq_norm, exp_add B, exp_nat_mul]
    gcongr
    · exact hc _ (by rw [Ride, A.z_directSection x hw.mem]; exact hw)
    · exact dist_exp hw.1 (hq.trans (by gcongr; linarith))
  have t := h.cauchy r
  rw [tcoeff_scalar, taylorSeries_fun_mul (analytic_ride p x b (seg_self _)),
    series_ride, taylorSeries_fun_pow, taylorSeries_fun_sub, taylorSeries_fun_id,
    taylorSeries_const, add_sub_assoc, ← map_sub] at t
  · rw [slot, x.property]; exact t
  all_goals fun_prop

lemma norm_sum_exp {ι : Type*} {s : Finset ι} {f : ι → ℂ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ exp B) :
    ‖∑ i ∈ s, f i‖ ≤ exp (s.card + B) := by
  refine (norm_sum_le_of_le _ h).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, exp_add]
  gcongr
  exact le_exp _

lemma pow_max {x : ℝ} (hx : 0 ≤ x) {m n : ℕ} (h : m ≤ n) :
    x^m ≤ max 1 (x^n) := by
  rcases le_total x 1 with hx'|hx'
  · exact (pow_le_one₀ hx hx').trans (le_max_left ..)
  · exact (pow_le_pow_right₀ hx' h).trans (le_max_right ..)

variable [Fintype Z] [DecidableEq Z]

structure GrowthBound (A : Cover L) (Z : Type u) [Fintype Z] [DecidableEq Z] (H J B : ℝ) : Prop where
  nonneg : 0 ≤ B
  one_le : 1 ≤ H
  bound {p : Point A Z} {q : ℂ} (D : ℕ) {w : Point A Z}
      (hp : Core L H p.z) (hq : ‖q‖ ≤ exp H) (hw : Core L J w.z) :
    ‖sheetTransport p q D w‖ ≤ exp (B + 20*H*D) * max 1 (dist w.z p.z ^ (2*D))

omit [Fintype Z] in
lemma sheetTransport_col (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (j : Fin D) :
    (sheetTransport p q D w).submatrix id (Prod.mk j) =
      mix p w (fun x y => sheet x.val y.val q D j 0) := rfl

lemma sky (A : Cover L) (H J : ℝ) (hH : 1 ≤ H) :
    ∃ B, 0 ≤ B ∧ ∀ (Z : Type u) [Fintype Z] [DecidableEq Z], GrowthBound A Z H J B := by
  obtain ⟨S,hS,cS⟩ := cap (H+1) (A.traceDual A.basis)
  obtain ⟨T,hT,cT⟩ := cap J A.basis
  let B := max (log A.deg + A.deg + S + T) 0
  refine ⟨B, le_max_right .., fun Z _ _ => ⟨le_max_right ..,hH,?_⟩⟩
  intro p q D w hp hq hw
  let d := log (max 1 (dist w.z p.z ^ (2*D)))
  have hd : exp d = max 1 (dist w.z p.z ^ (2*D)) := exp_log (by positivity)
  have est (x : p.Sheets) (y : w.Sheets) (j : Fin D) (b : Fin A.deg) (r : ℕ) (hr : r < 2*D) :
      ‖slot x.val (A.traceDual A.basis b) q j r *
        slot y.val (A.basis b) (A.z x.val) r 0‖ ≤ exp ((S+10*H*D)+(T+d)) := by
    rw [norm_mul, exp_add]; gcongr
    · refine (norm_slot p x _ q (by linarith) hp hq (fun a ha => cS a ha b) j r).trans ?_
      have hj : (j.val : ℝ) < D := by exact_mod_cast j.isLt
      have : (r : ℝ) < 2*D := by exact_mod_cast hr
      rw [exp_le_exp]
      nlinarith only [this, hj, hH, Nat.cast_nonneg (α := ℝ) D]
    · rw [slot_eq, seat_zero, show y.val A.t = w.z from y.property, x.property,
        norm_mul, norm_pow, ← dist_eq_norm, exp_add, hd]
      exact mul_le_mul (cT _ (by rw [y.property]; exact hw) b)
        (pow_max dist_nonneg hr.le) (by positivity) (by positivity)
  have est' (x : p.Sheets) (y : w.Sheets) (j : Fin D) :
      ‖sheet x.val y.val q D j 0‖ ≤ exp (A.deg + (2*D + ((S+10*H*D)+(T+d)))) := by
    simpa only [sheet, Finset.card_univ, Finset.card_range, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_ofNat] using norm_sum_exp (s := Finset.univ) fun b _ =>
        norm_sum_exp fun r hr => est x y j b r (Finset.mem_range.mp hr)
  refine (norm_cols_exp (T := sheetTransport p q D w) fun j =>
    (congrArg norm (sheetTransport_col p q D w j)).le.trans (norm_mix p w _ (fun x y => est' x y j))).trans ?_
  rw [← hd, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) D),
    Nat.cast_nonneg (α := ℝ) D,
    show log A.deg + A.deg + S + T ≤ B from le_max_left ..]

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
