module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Transport
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates.Line
import OAI.NumberTheory.Langlands.Price.CompareBasic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Thin transport: tiny vanishing

Phase tightening horizontally implies control vertically for the tiny
norm on charges. We deduce rigidity using limiting polynomials along
the complex line.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
open Lab Euler Filter Topology
open scoped NNRat
variable {C : TriCat} {ι : Type} {L : Lab ι} {P : L.Chart C}
  {z : ι → ℂ} {D : ℕ}
open Complex (I)

/-! ## Vertical rigidity of a polynomial -/
section
open Polynomial

private lemma height (z : ℂ) (hz : |z.im| ≤ z.re) {h : ℝ} (hp : 0 < h) :
    ‖z‖^2 < ‖z + h*I‖ * ‖z - h*I‖ := by
  calc
    ‖z‖^2 = ‖z^2‖ := (norm_pow ..).symm
    _ < ‖z^2 + ((h^2 : ℝ) : ℂ)‖ := by
      have nn : 0 ≤ (z^2).re := by
        simpa [sq_abs, pow_two, sub_nonneg] using sq_le_sq' (abs_le.mp hz).1 (abs_le.mp hz).2
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add,
        Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero, Complex.normSq_ofReal]
      exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (le_add_of_nonneg_right
        (by positivity))
    _ = _ := by
      rw [← norm_mul, ← sq_sub_sq, mul_pow, Complex.I_sq, mul_neg_one, sub_neg_eq_add,
        Complex.ofReal_pow]

private lemma taller (p : ℂ[X]) (n : ℕ) (hp : p.natDegree = n+1) :
    ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, 0 < h →
      ‖p.eval (x:ℂ)‖^2 < ‖p.eval (x+h*I)‖ * ‖p.eval (x-h*I)‖ := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    have pn : p ≠ 0 := by rintro rfl; simp at hp
    obtain ⟨r, hr⟩ := Complex.exists_root (f := p)
      (by rw [degree_eq_natDegree pn, hp]; exact_mod_cast n.succ_pos)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hr
    obtain ⟨rn, qn⟩ := mul_ne_zero_iff.mp pn
    rw [natDegree_mul rn qn, natDegree_X_sub_C] at hp
    have ev : ∀ᶠ x : ℝ in atTop, ∀ h : ℝ, 0 < h →
        0 < ‖q.eval (x+h*I)‖ * ‖q.eval (x-h*I)‖ ∧
        ‖q.eval (x:ℂ)‖^2 ≤ ‖q.eval (x+h*I)‖ * ‖q.eval (x-h*I)‖ := by
      cases n with
      | zero =>
        have eq := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by omega)
        rw [eq] at qn ⊢
        simp [pow_two, show q.coeff 0 ≠ 0 by simpa using qn]
      | succ n =>
        filter_upwards [ih n (by omega) q (by omega)] with x e h hh
        exact ⟨(sq_nonneg _).trans_lt (e h hh), (e h hh).le⟩
    filter_upwards [ev, eventually_ge_atTop (|r.im| + r.re)] with x e big h hh
    obtain ⟨pos, le⟩ := e h hh
    have xok : |((x:ℂ) - r).im| ≤ ((x:ℂ) - r).re := by
      simpa using (le_sub_iff_add_le.mpr big)
    simp only [eval_mul, eval_sub, eval_X, eval_C, norm_mul, mul_pow]
    rw [mul_mul_mul_comm _ ‖q.eval (x+h*I)‖,
      show (x:ℂ)+h*I-r = (x-r)+h*I by ring, sub_right_comm _ (h*I) r]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (sq_nonneg _))
      (mul_lt_mul_of_pos_right (height _ xok hh) pos)

end
variable {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
  {A : Action C E} {v : E → ι → ℝ}
variable {d : E} {q : ι → ℝ} [Price.InitialAPI]

/-! ## Horizontal and vertical at a narrow-layer test -/

variable (b : P.Bench D) (slide : Slide A P v)
  (thin : SlidesThin A P d q)

omit [Price.InitialAPI] in
private lemma horiz (hz : z ∈ L.tube) (q : ι → ℝ) (x : ℝ) :
    z + (x : ℂ) • rc q ∈ L.tube := by simpa [mem_tube]

include b slide thin

open CategoryTheory Limits in
private lemma horizontal (hz : z ∈ L.tube) (x : ℝ) {r : ℝ} (rp : 0 < r) :
    ∀ᶠ (t : ℚ≥0) in 𝓝[>] 0, ∀ X, A.liftId.Kill (t • d) X → ∀ a,
      (P.price z).Ioc a (a+t) X →
      (P.price (z + (x:ℂ) • rc q)).Ioc (a-r) (a+r) X := by
  obtain ⟨e, ep, fw⟩ := thin z hz x _ rp
  have hw := horiz hz q x
  rw [Complex.coe_smul] at *
  let w := z + x • rc q
  obtain ⟨f, fp, bw⟩ := thin w hw (-x) (r/2) (by positivity)
  rw [map_smul] at fw
  rw [show w + rc (-x • q) = z by simp [w]] at bw
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds ep),
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds fp),
    cheap b slide hw d 1 one_pos,
    tendsto_rat.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds
      (show 0 < r/2 by positivity)))] with t te tf toll tr X kill a band
  refine ⟨fw X (kill.grow te) a band.1, (P.price w).low_of_orth ?_⟩
  intro Y hy g
  obtain ⟨U, V, hi, lo, i, _, cut⟩ := (P.price w).exists_cut (a+r) X
  have ku := ((lens A _).cut ⟨hi, lo, cut.ext⟩ toll kill).1
  have high := bw U (ku.grow tf) _ hi
  change (t:ℝ) ≤ r/2 at tr
  obtain ⟨j, rfl⟩ := (P.price w).lift cut lo hy g
  rw [(P.price z).orth high ((P.price z).low_mono band.2 (by linarith)) i, comp_zero]

open Real in
private lemma vertical (hz : z ∈ L.tube) (x : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ r : ℝ, 0 < r → r < 1/2 →
      ∀ᶠ (t : ℚ≥0) in 𝓝[>] 0, ∀ X, A.liftId.Kill (t • d) X → ∀ a,
        (P.price z).Ioc a (a+t) X →
        cos (π*r) * ‖(P.line z (rc q) X).eval (x+h*I)‖ ≤
          (1+r) * ‖(P.line z (rc q) X).eval (x:ℂ)‖ := by
  let w := z + (x:ℂ) • rc q
  have hw : w ∈ L.tube := horiz hz q x
  have cont : Continuous (fun h : ℝ => w + h • ic q) := by fun_prop
  obtain ⟨δ, δp, sub⟩ := Metric.mem_nhds_iff.mp ((cont.tendsto 0)
    (L.open_tube.mem_nhds (by simpa)))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) δp] with h hh r rp rs
  let u := (-h) • q
  have path (s : ℝ) (hs : s ∈ Set.Icc 0 1) : w - s • ic u ∈ L.tube := by
    unfold u
    rw [map_smul, smul_smul, mul_neg, neg_smul, sub_neg_eq_add]
    apply sub (a := s*h)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh ⊢
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt hh
  have tu : SlidesThin A P d u := by
    intro z hz t
    rw [show t • u = (t * -h) • q from (mul_smul ..).symm]
    exact thin z hz _
  let R := P.price (w - (1:ℝ) • ic u)
  have v : A.liftId.Tiny (P.price w) [d] R.Z 1 := by
    apply transport b slide zero_le_one zero_le_one u path _
      (.inr ⟨_, List.mem_cons_self, tu⟩)
    · exact Lift.tiny_of_bound fun X _ => by rw [one_mul]; exact R.norm_Z_le_mass X
    · exact fun _ _ _ _ _ _ e => R.add e
  filter_upwards [v (1+r) (by linarith), horizontal b slide thin hz x rp]
    with t bound hw' X kill a band
  have eq : z + ((x:ℂ) + h*I) • rc q = w - (1:ℝ) • ic u := by
    unfold w u
    rw [add_smul, mul_smul, Complex.coe_smul _ (I • rc q), one_smul, map_smul, neg_smul,
      sub_neg_eq_add, add_assoc]
    rfl
  rw [b.line_eval (by rw [eq]; exact path _ ⟨zero_le_one, le_rfl⟩), b.line_eval hw, eq]
  rcases le_total 0 (cos (π*r)) with cp | cn
  · refine (mul_le_mul_of_nonneg_left (bound X ⟨kill, trivial⟩) cp).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (((P.price w).cos_mul_mass_le_narrow rp rs
      (hw' X kill a band)).trans (abs_le.mp (abs_turnRe_le ..)).2) (by positivity)
  · exact (mul_nonpos_of_nonpos_of_nonneg cn (norm_nonneg _)).trans (by positivity)

open scoped CoeffNorm

omit b slide thin [Price.InitialAPI] in
open Real in
private lemma impossible {α : Type} (f : Filter α) [f.NeBot]
    (p : α → Polynomial ℂ) (m : α → ℝ) {ε K : ℝ} (ep : 0 < ε)
    (deg : ∀ t, (p t).natDegree ≤ D) (nn : ∀ t, 0 ≤ m t)
    (bd : ∀ t, ‖p t‖ ≤ K * m t)
    (big : ∀ᶠ t in f, ε * m t < ‖(p t).coeff 1‖)
    (vert : ∀ x : ℝ, ∀ᶠ h : ℝ in 𝓝 0, ∀ r : ℝ, 0 < r → r < 1/2 → ∀ᶠ t in f,
      cos (π*r) * ‖(p t).eval (x+h*I)‖ ≤ (1+r)*‖(p t).eval (x:ℂ)‖) :
    False := by
  have pos := big.mono (q := fun t => 0 < m t) fun t ht => by
    refine (nn t).lt_or_eq.resolve_right fun e => ?_
    have h := ht.trans_le ((norm_coeff_le_poly ..).trans (bd t))
    rw [← e, mul_zero, mul_zero] at h
    exact lt_irrefl _ h
  let u := Ultrafilter.of f
  have uf : (u : Filter α) ≤ f := Ultrafilter.of_le _
  let s (t) : ℂ := ((m t)⁻¹ : ℝ)
  have sn (t) : ‖s t‖ = (m t)⁻¹ := Complex.norm_of_nonneg (inv_nonneg.mpr (nn t))
  let g (t) := s t • p t
  have gd (t) : (g t).natDegree ≤ D := (Polynomial.natDegree_smul_le ..).trans (deg t)
  obtain ⟨q, -, hq⟩ := (Poly.compact D K).ultrafilter_le_nhds' (u.map g) (by
    apply uf
    filter_upwards [pos] with t ht
    refine ⟨gd t, ?_⟩
    change ‖s t • _‖ ≤ _
    rw [norm_smul, sn, inv_mul_le_iff₀ ht, mul_comm _ K]
    exact bd t)
  change Tendsto g (u : Filter α) (𝓝 q) at hq
  have nz : ε ≤ ‖q.coeff 1‖ := by
    apply ge_of_tendsto (Poly.tendsto_coeff hq 1).norm
    apply uf
    filter_upwards [pos, big] with t ht hi
    unfold g
    rw [Polynomial.coeff_smul, norm_smul, sn, le_inv_mul_iff₀ ht, mul_comm _ ε]
    exact hi.le
  have lim (z : ℂ) := (Poly.tendsto_eval (Eventually.of_forall gd) hq
    (tendsto_const_nhds (x := z))).norm
  have both (x : ℝ) :
      ∀ᶠ h : ℝ in 𝓝 0, ‖q.eval (x+h*I)‖ ≤ ‖q.eval (x:ℂ)‖ := by
    filter_upwards [vert x] with h hh
    have step (r : ℝ) (rp : 0 < r) (rs : r < 1/2) :
        cos (π*r) * ‖q.eval (x+h*I)‖ ≤ (1+r)*‖q.eval (x:ℂ)‖ := by
      apply le_of_tendsto_of_tendsto ((lim _).const_mul _) ((lim _).const_mul _)
      apply uf
      filter_upwards [hh r rp rs] with t ht
      simp only [g, Polynomial.eval_smul, norm_smul]
      linear_combination ‖s t‖*ht
    have t : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (le_of_tendsto_of_tendsto
      (((continuous_cos.tendsto _).comp (t.const_mul π)).mul_const ‖q.eval (x+h*I)‖)
      ((t.const_add 1).mul_const ‖q.eval (x:ℂ)‖) (by
        filter_upwards [eventually_mem_nhdsWithin, t.eventually
          (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with r rp rs using step r rp rs))
  cases eq : q.natDegree with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero eq] at nz
    simp at nz
    exact ep.not_ge nz
  | succ n =>
    obtain ⟨x, hx⟩ := (taller q n eq).exists
    have neg : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    obtain ⟨h, hp, plus, minus⟩ := (eventually_mem_nhdsWithin.and
      (((both x).and (neg.eventually (both x))).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists
    rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at minus
    exact (hx h hp).not_ge ((mul_le_mul plus minus (norm_nonneg _) (norm_nonneg _)).trans
      (sq _).symm.le)

public lemma tiny_zero (hz : z ∈ L.tube)
    (add : C.AddOn (A.liftId.Supported d) (fun X => (P.line z (rc q) X).coeff 1)) :
    A.liftId.Tiny (P.price z) [d] (fun X => (P.line z (rc q) X).coeff 1) 0 := by
  intro ε ep
  by_contra bad
  let s := lens A (P.price z)
  let Test (t : ℚ≥0) (X : C) :=
    ε*s.P.mass X < ‖(P.line z (rc q) X).coeff 1‖ ∧
    A.liftId.Kill (t • d) X ∧ ∃ a : ℝ, s.P.Ioc a (a+t) X
  have failures : ∀ᶠ (t : ℚ≥0) in 𝓝[>] 0, ∃ X, Test t X := by
    filter_upwards [eventually_mem_nhdsWithin, (cheap b slide hz).small [d] one_pos]
      with t tp toll
    by_contra! h
    refine bad (s.controls_narrow (add.mono fun _ h => h.1) (NNRat.cast_pos.mpr tp)
      tp toll ?_)
    intro a y X _ le band on
    exact le_of_not_gt fun gt =>
      h X ⟨gt, on.1, a, band.1, s.P.low_mono band.2 le⟩
  have : Nonempty (C : Type) := by obtain ⟨_, X, _⟩ := failures.exists; exact ⟨X⟩
  let X (t) := Classical.epsilon (Test t)
  have ev : ∀ᶠ (t : ℚ≥0) in 𝓝[>] 0, Test t (X t) :=
    failures.mono fun _ h => Classical.epsilon_spec h
  obtain ⟨m, mp, fits⟩ := (mem_tube.mp hz).exists_fitsC (rc q)
  obtain ⟨_, _, est⟩ := norm_line D mp
  apply impossible (𝓝[>] (0 : ℚ≥0)) (fun t => P.line z (rc q) (X t))
    (fun t => s.P.mass (X t)) ep (fun _ => b.degree_line ..) (fun _ => s.P.mass_nonneg _)
    (fun _ => est b hz fits _) (ev.mono fun _ h => h.1)
  intro x
  filter_upwards [vertical b slide thin hz x] with h fee r rp rs
  filter_upwards [ev, fee r rp rs] with t test ft
  obtain ⟨-, kill, a, band⟩ := test
  exact ft _ kill _ band

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Rates
