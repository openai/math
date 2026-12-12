module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFront

/-!
# Choosing a common line
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Polynomial Filter Topology Curves

lemma radicalMap (p : ℤ[X]) (sq : Squarefree p) :
    IsRadical (p.map (algebraMap ℤ ℚ)) := by
  let := Polynomial.algebra ℤ ℚ
  have := Polynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  rw [isRadical_iff_span_singleton]
  change (Ideal.span {algebraMap ℤ[X] ℚ[X] p}).radical ≤ Ideal.span {algebraMap ℤ[X] ℚ[X] p}
  rw [← Set.image_singleton, ← Ideal.map_span, ← IsLocalization.map_radical
    ((nonZeroDivisors ℤ).map C) ℚ[X],
    (isRadical_iff_span_singleton.mp sq.isRadical).radical]

lemma removeRepeated (p : ℤ[X]) (hp : p.eval 0 = 1) :
    ∃ q : ℤ[X], q.eval 0 = 1 ∧ Squarefree q ∧ ∃ n : ℕ, p ∣ q ^ n := by
  obtain ⟨q,n,sq,dvd,hd⟩ := exists_squarefree_dvd_pow_of_ne_zero
    (show p ≠ 0 by rintro rfl; simp at hp)
  have hq : IsUnit (q.eval 0) := by
    rw [isUnit_iff_dvd_one, ← hp]
    exact map_dvd (evalRingHom 0) dvd
  rcases Int.isUnit_iff.mp hq with h | h
  · exact ⟨q,h,sq,n,hd⟩
  refine ⟨-q, by simp [h], fun a ha => sq a (dvd_neg.mp ha), n, ?_⟩
  exact hd.trans (pow_dvd_pow_of_dvd (dvd_neg.mpr dvd_rfl) _)

/-- A normalized hyperbolic base removing any given required punctures
of integral type. Anchor chosen arbitrarily small. -/
lemma widen (p : ℤ[X]) (hp : p.eval 0 = 1) (small : ℚ → Prop)
    (hs : ∀ᶠ a in 𝓝[>] (0 : ℚ), small a) :
    ∃ B : L.Base, small B.a ∧ ∀ z : B.plane, p.eval₂ (algebraMap ℤ ℂ) (z : ℂ) ≠ 0 := by
  obtain ⟨q,hq,sq,n,hn⟩ := removeRepeated ((1-X)*p) (by simp [hp])
  rw [← coeff_zero_eq_eval_zero] at hq
  have c : ¬ X ∣ q.map (algebraMap ℤ ℚ) := by
    rw [X_dvd_iff, coeff_map, hq, map_one]
    exact one_ne_zero
  let L : Line ℚ :=
    ⟨X * q.map (algebraMap ℤ ℚ), mul_ne_zero X_ne_zero (fun h => c (by rw [h]; exact dvd_zero _))⟩
  have pole (z : ℂ) (h : z * (1-z) * p.eval₂ (algebraMap ℤ ℂ) z = 0) :
      z ∈ L.poles (algebraMap ℚ ℂ) := by
    rw [L.mem_poles, show L.d = _ * _ from rfl, eval₂_mul, eval₂_X]
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
    rw [mul_assoc, mul_eq_zero] at h
    rcases h with h | h
    · rw [h, zero_mul]
    have := map_dvd (eval₂RingHom (algebraMap ℤ ℂ) z) hn
    rw [map_pow, map_mul, map_sub, map_one, coe_eval₂RingHom, eval₂_X, h] at this
    refine mul_eq_zero_of_right _ ?_
    exact not_not.mp (fun hq => pow_ne_zero n hq (zero_dvd_iff.mp this))
  have little : ∀ᶠ a : ℚ in 𝓝[>] (0 : ℚ), 10 * a < 1 ∧
      ∀ z ∈ L.poles (algebraMap ℚ ℂ), z ≠ 0 → 10 * (a:ℝ) < ‖z‖ := by
    apply nhdsWithin_le_nhds
    refine Eventually.and
      ((show Continuous (fun a : ℚ => 10 * a) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by norm_num))) ?_
    rw [eventually_all_finset]
    intro z _
    rw [eventually_all]
    intro hz
    exact (show Continuous (fun a : ℚ => 10 * (a : ℝ)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa using hz))
  obtain ⟨a,sa,pos,ha,clear⟩ :=
    (hs.and ((eventually_mem_nhdsWithin).and little)).exists
  refine ⟨⟨L,?_,⟨q,hq,rfl⟩,?_,a,pos,ha.le,clear⟩, sa, fun z h =>
    z.prop (pole _ (by rw [h,mul_zero]))⟩
  · exact separable_X.mul (PerfectField.separable_iff_squarefree.mpr
      ((radicalMap _ sq).squarefree
        (fun h => c (by rw [h]; exact dvd_zero _)))) (irreducible_X.coprime_iff_not_dvd.mpr c)
  · simpa [Nat.succ_le_iff] using
      (Finset.one_lt_card.mpr ⟨0, pole _ (by simp), 1, pole _ (by simp), zero_ne_one⟩)

public lemma stretch_pos (S : Setup) : 0 < stretch S :=
  Nat.factorial_pos _

public lemma exists_suitable {I : Type} [Finite I] (S : I → Setup) :
    ∃ B : L.Base, Suitable B S := by
  choose q qc qd using fun i => (S i).base.shape
  let := Fintype.ofFinite I
  let p : ℤ[X] := ∏ i, (q i).comp (X ^ stretch (S i))
  have hp : p.eval 0 = 1 := by
    rw [eval_prod]
    exact Finset.prod_eq_one (fun i _ => by rw [eval_comp, eval_pow, eval_X,
      zero_pow (stretch_pos _).ne', ← coeff_zero_eq_eval_zero, qc])
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℚ), ∀ i,
      (2 * a) ^ stretch (S i) < (S i).base.a := by
    rw [eventually_all]
    intro i
    apply nhdsWithin_le_nhds
    exact (show Continuous (fun a : ℚ => (2 * a) ^ stretch (S i)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simpa [zero_pow (stretch_pos (S i)).ne'] using (S i).base.pos))
  obtain ⟨B,hs,h⟩ := widen p hp _ hsmall
  refine ⟨B,fun i => ⟨stretch_pos _, fun z => ?_, (hs i).le⟩⟩
  specialize h z
  rw [eval₂_finsetProd, Finset.prod_ne_zero_iff] at h
  specialize h i (Finset.mem_univ i)
  rw [eval₂_comp, eval₂_pow, eval₂_X] at h
  apply mt ((S i).base.line.mem_poles _ _).mp
  rw [qd, eval₂_mul, eval₂_X, eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact mul_ne_zero (pow_ne_zero _ (B.ne_zero z)) h

namespace Power

variable {B C : L.Base} {e : ℕ} (h : Power B C e)

public lemma cusp {x : B.plane} (hx : ‖(x : ℂ)‖ < 2 * (B.a:ℝ)) :
    ‖(h.map x : ℂ)‖ < (C.a:ℝ) := by
  change ‖(x : ℂ)^e‖ < _
  rw [norm_pow]
  exact (pow_lt_pow_left₀ hx (norm_nonneg _) h.pos.ne').trans_le (by exact_mod_cast h.small)

lemma small_segment {z : ℂ} (hz : z ∈ segment ℝ (C.anchor : ℂ) (h.map B.anchor)) :
    ‖z‖ < 2 * (C.a:ℝ) ∧ z ≠ 0 := by
  constructor
  · rw [← mem_ball_zero_iff]
    apply (convex_ball ..).segment_subset _ _ hz
    · rw [mem_ball_zero_iff]
      exact C.norm_a.trans_lt (by linarith [C.pos_real])
    · rw [mem_ball_zero_iff]
      exact (h.cusp (B.norm_a.trans_lt (by linarith [B.pos_real]))).trans
        (by linarith [C.pos_real])
  · have hzpos : 0 < Complex.re z := by
      apply (convex_halfSpace_gt Complex.reLm.isLinear _).segment_subset _ _ hz
      · change 0 < Complex.re (C.a:ℂ)
        simpa using C.pos_real
      · change 0 < Complex.re ((B.a:ℂ)^e)
        rw [← Rat.cast_pow, Complex.ratCast_re]
        exact_mod_cast pow_pos B.pos _
    exact fun eq => by simp [eq] at hzpos

public lemma segment_subset : segment ℝ (C.anchor : ℂ) (h.map B.anchor) ⊆ C.plane := by
  intro z hz
  obtain ⟨small,ne⟩ := h.small_segment hz
  exact C.mem_plane ne (small.le.trans (by linarith [C.pos_real]))

public lemma head_eq : h.head = segPath _ _ h.segment_subset :=
  direct_eq _

public lemma inCusp : C.InCusp (segPathRep _ _ h.segment_subset) :=
  fun t => (h.small_segment (segPathRep_mem _ t)).1

end Power
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
