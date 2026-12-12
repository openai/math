module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Clip
public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip
import OAI.NumberTheory.Transcendence.Arith.Gauge.Clipping
import OAI.NumberTheory.Transcendence.Shared.Rank
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Denominator
import OAI.NumberTheory.Transcendence.Arith.Gauge.Minkowski

/-!
# Clipping applications (Gaussian and absolute)

Discharges two assembly nodes using the shared clipping argument:

* `Clip` for growing-cover period relations (P1) — Gaussian partial
  inverse with controlled joint height;
* `AbsoluteClip` (P3 transport) — clipping the matrix of a section
  over the algebraic closure.

In the Gaussian case the elementary Euclidean property gives both
hypotheses of the clipping argument (rounding and normalization). In
the absolute case we give a proof of the extra rounding property:
there's an algebraic integer within 2 in every archimedean absolute
value (simultaneously). We use a polynomial of high degree with
controlled coefficients after translating to the desired center.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Real
open Module (Basis finrank)
open scoped Classical

open Matrix
universe u v w

namespace GaussianClip

open IntermediateField
open scoped ComplexConjugate

private abbrev G := ℚ⟮Complex.I⟯


private def i : G := ⟨Complex.I, mem_adjoin_simple_self ℚ _⟩
private abbrev emb : G →+* ℂ := G.val.toRingHom
private theorem i_sq : i^2 = -1 := emb.injective (by
  rw [map_pow, map_neg, map_one]; exact Complex.I_sq)

open Polynomial in
private theorem fdG : FiniteDimensional ℚ G :=
  adjoin.finiteDimensional ⟨_, monic_X_pow_sub_C (-1) (show (2:ℕ) ≠ 0 from by decide),
    by simp⟩
attribute [local instance] fdG
private theorem arch (v : Emb G) (hv : v.base = none) (x : G) :
    v.abv x = ‖emb x‖ := by
  obtain ⟨_, σ⟩ := v
  cases hv
  change _ →+* ℂ at σ
  change ‖σ x‖ = _
  have h (f : G →+* ℂ) (he : σ i = f i) : σ x = f x := by
    have : σ.toRatAlgHom = f.toRatAlgHom := by
      apply adjoin_algHom_ext
      rintro _ rfl
      exact he
    exact DFunLike.congr_fun this x
  have : σ i ^ 2 = Complex.I ^ 2 := by rw [← map_pow, i_sq, map_neg, map_one, Complex.I_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h'|h'
  · rw [h emb h']
  · rw [h ((starRingEnd ℂ).comp emb) (h'.trans Complex.conj_I.symm), RingHom.comp_apply, Complex.norm_conj]

private theorem gauss {z : ℂ} (hz : z ∈ gaussian) : z ∈ G := by
  obtain ⟨a, b, rfl⟩ := mem_gaussian.mp hz
  exact add_mem (intCast_mem _ _) (mul_mem (intCast_mem _ _) i.property)

private theorem integral {z : G} (hz : emb z ∈ gaussian) (v : Emb G) (hv : v.base ≠ none) :
    v.abv z ≤ 1 := by
  obtain ⟨a, b, h⟩ := mem_gaussian.mp hz
  have : z = a + b*i := emb.injective (by rw [map_add, map_mul, map_intCast, map_intCast]; exact h)
  rw [this]
  have hi : v.abv i ^ 2 = 1 := by rw [←map_pow, i_sq]; simp
  have hna := v.isNonarchimedean hv
  have hInt (n : ℤ) : v.abv (n : G) ≤ 1 :=
    hna.apply_intCast_le_one (by simp) (map_one _) (AbsoluteValue.map_neg _)
  apply (hna ..).trans (max_le (hInt a) ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.abv.nonneg _) (hInt b)).trans (by nlinarith)

private theorem approx (c : ℂ) : ∃ z : G, emb z ∈ gaussian ∧ ‖c - emb z‖ ≤ 3/4 := by
  let x : ℂ := round c.re + round c.im * Complex.I
  have hx : x ∈ gaussian := mem_gaussian.mpr ⟨_, _, rfl⟩
  refine ⟨⟨x, gauss hx⟩, hx, ?_⟩
  change ‖c-x‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [x]
  nlinarith [abs_le.mp (abs_sub_round c.re), abs_le.mp (abs_sub_round c.im)]

-- Divide out an approximate smallest denominator. The elementary
-- nearest-Gaussian rounding is enough, so no need for the ideal theory.
private theorem clear {I : Type*} [Finite I] (y : I → G) :
    ∃ a : G, a ≠ 0 ∧ emb a ∈ gaussian ∧ ‖emb a‖ ≤ exp (affineHeight y) ∧
      ∀ j, emb (a*y j) ∈ gaussian ∧ ‖emb (a*y j)‖ ≤ exp (affineHeight y) := by
  let s := {w | ∀ v : Emb G, v.base ≠ none → v.abv w ≤ exp (v.logsAff y)}
  have hfy := Set.finite_range y
  let Good (t : G) := ∀ v : Emb G, v.abv t ≤ exp (v.logsAff y)
  have ho : Good 1 := fun v => by rw [map_one]; exact one_le_exp (v.logsAff_nonneg hfy)
  have hb (w : G) (hw : w ∈ s) (hne : w ≠ 0) (t : G) (ht : Good t) (hne' : t ≠ 0) :
      log ‖emb t‖ ≤ affineHeight y + log ‖emb w‖ := by
    have hh : log ‖emb t‖ - log ‖emb w‖ ≤ affineHeight y - 0 := by
      rw [← Emb.mean_arch (K := (G : Type)) (_ - _), ← Emb.mean_logsAff hfy,
        ← Emb.product_formula w, ← Emb.mean_sub]
      apply Emb.mean_mono (Emb.light_arch _) ((Emb.light_logsAff hfy).sub (Emb.light_log w))
      intro v
      unfold Emb.arch
      split
      · rename_i hv
        rw [← arch v hv t, ← arch v hv w, sub_le_sub_iff_right]
        exact (log_le_iff_le_exp ((v.abv.pos_iff).mpr hne')).mpr (ht v)
      · rename_i hv
        exact sub_nonneg.mpr ((log_le_iff_le_exp ((v.abv.pos_iff).mpr hne)).mpr (hw v hv))
    linarith
  let r := (fun w => log ‖emb w‖) '' (s \ {0})
  have hr : r.Nonempty := ⟨_, 1, ⟨fun v _ => ho v, one_ne_zero⟩, rfl⟩
  have hr' : BddBelow r := by
    refine ⟨log ‖emb 1‖ - affineHeight y, ?_⟩
    rintro _ ⟨w, ⟨hw, hne⟩, rfl⟩
    linarith [hb w hw hne 1 ho one_ne_zero]
  obtain ⟨_, ⟨w, ⟨hw, hne⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hr
    (show sInf r < sInf r - log (3/4) from
      by linarith [log_neg (show (0:ℝ) < 3/4 by norm_num) (by norm_num)])
  change w ≠ 0 at hne
  have hw0 : 0 < ‖emb w‖ := norm_pos_iff.mpr ((map_ne_zero emb).mpr hne)
  suffices hs : ∀ t : G, Good t →
      emb (w⁻¹ * t) ∈ gaussian ∧ ‖emb (w⁻¹ * t)‖ ≤ exp (affineHeight y) by
    have hw := hs 1 ho
    rw [mul_one] at hw
    exact ⟨_, inv_ne_zero hne, hw.1, hw.2, fun j => hs _ (fun v => v.abv_le_exp_logsAff hfy j)⟩
  intro t ht
  rw [← div_eq_inv_mul, map_div₀]
  constructor
  · obtain ⟨z, hz, hz'⟩ := approx (emb t / emb w)
    suffices ht : t - z*w = 0 by
      rw [sub_eq_zero.mp ht, map_mul, mul_div_cancel_right₀ _ ((map_ne_zero emb).mpr hne)]
      exact hz
    by_contra h
    have hd : t-z*w ∈ s := by
      intro v hv
      rw [sub_eq_add_neg]
      apply (v.isNonarchimedean hv ..).trans (max_le (ht v) ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_of_le_one_left (v.abv.nonneg _) (integral hz v hv)).trans (hw v hv)
    have hpos : 0 < ‖emb (t-z*w)‖ := norm_pos_iff.mpr ((map_ne_zero emb).mpr h)
    have ha := csInf_le hr' (show log ‖emb (t-z*w)‖ ∈ r from ⟨_, ⟨hd, h⟩, rfl⟩)
    rw [div_sub' ((map_ne_zero emb).mpr hne), mul_comm (emb w), ← map_mul, ← map_sub, norm_div] at hz'
    have ha' := log_le_log (div_pos hpos hw0) hz'
    rw [log_div hpos.ne' hw0.ne'] at ha'
    linarith
  · by_cases h : t = 0
    · rw [h, map_zero, zero_div, norm_zero]; positivity
    have ht0 : 0 < ‖emb t‖ := norm_pos_iff.mpr ((map_ne_zero emb).mpr h)
    rw [norm_div, ← log_le_iff_le_exp (div_pos ht0 hw0), log_div ht0.ne' hw0.ne']
    exact sub_le_iff_le_add.mpr (hb w hw hne t ht h)

private theorem props : Gauge.Clipping.Properties G where
  round c := by
    obtain ⟨z, hz, h⟩ := approx (emb c)
    exact ⟨_, integral hz, fun v hv => by rw [arch v hv, map_sub]; exact h.trans (by norm_num)⟩
  box y := by
    obtain ⟨a, h, _, _, hy⟩ := clear y
    refine ⟨_, h, fun v j => ?_⟩
    unfold Emb.arch
    split
    · rename_i hv
      rw [arch v hv]
      exact (hy j).2.trans (exp_le_exp.mpr (by linarith))
    · rw [exp_zero]
      exact integral (hy j).1 v ‹_›

private theorem clear_nat {I : Type*} [Finite I] (y : I → G) :
    ∃ D : ℕ, 0 < D ∧ D ≤ exp (2 * affineHeight y) ∧
      (∀ j, (D : ℂ) * emb (y j) ∈ gaussian) ∧
      (∀ j, ‖emb (y j)‖ ≤ exp (affineHeight y)) := by
  obtain ⟨a, hne, ⟨z, hz⟩, ha, hy⟩ := clear y
  let D := z.norm.natAbs
  have hd : (D : ℝ) = ‖emb a‖^2 := by
    rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_real_norm,
      hz, Complex.normSq_eq_norm_sq]
  have hd0 : 0 < (D:ℝ) := hd.symm ▸ sq_pos_of_pos (norm_pos_iff.mpr ((map_ne_zero emb).mpr hne))
  have hD : 0 < D := by exact_mod_cast hd0
  refine ⟨D, hD, ?_, fun j => ?_, fun j => ?_⟩
  · rw [hd, two_mul, exp_add, ← sq]
    gcongr
  · rw [GaussianInt.natCast_natAbs_norm, GaussianInt.intCast_complex_norm,
      ← Complex.mul_conj, mul_comm _ (conj _), mul_assoc, hz, ← map_mul]
    exact gaussian.mul_mem ⟨star z, by rw [← hz]; exact GaussianInt.toComplex_star z⟩ (hy j).1
  · have h1 : 1 ≤ (D:ℝ) := by exact_mod_cast hD
    have ha1 : 1 ≤ ‖emb a‖ := by nlinarith [norm_nonneg (emb a)]
    refine (le_mul_of_one_le_left (norm_nonneg _) ha1).trans ?_
    rw [← norm_mul, ← map_mul]
    exact (hy j).2

private theorem cost {I : Type*} [Finite I] {y : I → G} {d : ℕ} {H : ℝ}
    (hH : 0 ≤ H) (dpos : 0 < d) (hd : d ≤ exp H)
    (hy : ∀ j, ‖emb (y j)‖ ≤ exp H)
    (ha : ∀ j, (d:ℂ)*emb (y j) ∈ gaussian) : affineHeight y ≤ 2*H := by
  have hne : (d:G) ≠ 0 := by exact_mod_cast dpos.ne'
  rw [affineHeight, ← sub_zero (2*H), ← Emb.mean_arch (K := (G:Type)) (2*H),
    ← Emb.product_formula (d:G), ← Emb.mean_sub]
  let z (j : Option I) := j.elim (1:G) y
  apply Emb.projectiveHeight_le (x := z) (Set.finite_range _)
    (fun h => one_ne_zero (congrFun h none))
    ((Emb.light_arch _).sub (Emb.light_log _))
  intro v j
  rw [exp_sub, exp_log ((v.abv.pos_iff).mpr hne), le_div_iff₀' ((v.abv.pos_iff).mpr hne),
    ← map_mul]
  unfold Emb.arch
  split
  · rename_i hv
    rw [arch v hv, map_mul, map_natCast, norm_mul, Complex.norm_natCast,
      two_mul, exp_add]
    apply mul_le_mul hd _ (norm_nonneg _) (exp_pos _).le
    cases j
    · simpa [z] using one_le_exp hH
    · exact hy _
  · rw [exp_zero]
    apply integral _ v ‹_›
    rw [map_mul, map_natCast]
    cases j
    · simp [z]
    · exact ha _

variable {m n : Type*} [Fintype m] [Fintype n]

private theorem square [DecidableEq n]
    (A : Matrix n n ℂ) (hs : A.det ≠ 0) (H : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ exp H)
    (d : ℕ) (dpos : 0 < d) (hd : d ≤ exp H)
    (ha : ∀ i j, (d : ℂ) * A i j ∈ gaussian)
    (ρ : ℝ) (ρpos : 0 < ρ) (hρ : ρ ≤ 1) :
    let H' := 100 * (H + log ((Fintype.card n : ℝ) + 1) + 1) / ρ
    ∃ (B : Matrix n n ℂ) (D : ℕ), (∀ i j, ‖B i j‖ ≤ exp H') ∧
      0 < D ∧ D ≤ exp H' ∧ (∀ i j, (D : ℂ) * B i j ∈ gaussian) ∧
      ↑(1 - A * B).rank ≤ ρ * Fintype.card n := by
  intro H'
  have hH : 0 ≤ H := one_le_exp_iff.mp (le_trans (by exact_mod_cast dpos) hd)
  have hm (i j) : A i j ∈ G := by
    have := G.div_mem (gauss (ha i j)) (G.natCast_mem d)
    rwa [mul_div_cancel_left₀ _ (by exact_mod_cast dpos.ne')] at this
  let X := Matrix.of (fun i j => (⟨A i j, hm i j⟩:G))
  have he : X.map emb = A := rfl
  have hX : Function.Surjective X.mulVec := by
    rw [← surjective_mulVec_map_iff X emb, he, mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hs
  have := props
  obtain ⟨Y, hr, hht⟩ := Gauge.Clipping.right_inverse X hX ρpos hρ
    (show 0 ≤ 2*H by positivity)
    (fun j => cost hH dpos hd (fun i => hA i j) (fun i => ha i j))
  let y := fun ij : n × n => Y ij.1 ij.2
  have hl : 0 ≤ log ((Fintype.card n:ℝ)+1) := log_nonneg (by simp)
  have hle : 2 * affineHeight y ≤ H' := by
    apply le_trans (mul_le_mul_of_nonneg_left hht (by norm_num))
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hl, hH]) ρpos.le
  obtain ⟨D, hD, hD', hY, hY'⟩ := clear_nat y
  refine ⟨Y.map emb, D, fun i j => (hY' (i, j)).trans (exp_le_exp.mpr (by
      linarith only [hle, affineHeight_nonneg y])),
    hD, hD'.trans (exp_le_exp.mpr hle), fun i j => hY (i, j), ?_⟩
  rwa [← he, ← Matrix.map_mul, ← Matrix.map_one emb (by simp) (by simp),
    ← Matrix.map_sub emb (by simp), rank_map]

private theorem rank_mul_eq_of_left {q : Type*}
    (A : Matrix m n ℂ) (P : Matrix q m ℂ) (h : A.rank ≤ (P*A).rank) (D : Matrix n n ℂ) :
    (P * (A * D)).rank = (A * D).rank := by
  let k (X : Matrix m n ℂ) := X.mulVecLin.range ⊓ P.mulVecLin.ker
  have eqn (X : Matrix m n ℂ) : (P*X).rank + finrank ℂ (k X) = X.rank := by
    rw [rank, mulVecLin_mul, LinearMap.range_comp]
    exact P.mulVecLin.finrank_map_add_finrank_inf_ker _
  have hk : k (A*D) ≤ k A :=
    inf_le_inf_right _ (by rw [mulVecLin_mul]; exact LinearMap.range_comp_le_range ..)
  have := Submodule.finrank_mono hk
  have := eqn A
  have := eqn (A*D)
  omega

variable {q : Type*} [Fintype q] [DecidableEq m] [DecidableEq n]

omit [Fintype m] [Fintype n] in
private theorem insertion (C : Matrix q q ℂ) (r : q ↪ m) (s : q ↪ n) (i j) :
    let P := (1 : Matrix m m ℂ).submatrix r id
    let Q := (1 : Matrix n n ℂ).submatrix id s
    (Q*C*P) i j = 0 ∨ ∃ a b, (Q*C*P) i j = C a b := by
  simp only [mul_apply, submatrix_apply, one_apply, id_eq, ite_mul, one_mul, zero_mul]
  by_cases hi : ∃ a, i = s a
  · obtain ⟨a, rfl⟩ := hi
    by_cases hj : ∃ b, r b = j
    · obtain ⟨b, rfl⟩ := hj
      exact .inr ⟨a, b, by simp [s.injective.eq_iff, r.injective.eq_iff]⟩
    · push Not at hj
      simp [hj]
  · push Not at hi
    simp [hi]

end GaussianClip

open GaussianClip in
theorem Clip.assemblyStep : Clip.{u, v} where
  inverse {m n} _ _ _ _ A H hA d dpos hd ha ρ ρpos hρ := by
    intro H'
    obtain ⟨r, s, h⟩ := exists_submatrix_det_ne_zero A (q := Fin A.rank) (by simp)
    obtain ⟨C, D, hC, hD, hD', hDC, hk⟩ := square _ h H (fun i j => hA _ _) d dpos hd
      (fun i j => ha _ _) ρ ρpos hρ
    rw [Fintype.card_fin] at hC hD' hk
    let P := (1 : Matrix m m ℂ).submatrix r id
    let Q := (1 : Matrix n n ℂ).submatrix id s
    let B := Q*C*P
    have he : A.submatrix r s = P*A*Q := by
      ext
      simp [P, Q, mul_apply, one_apply]
    rw [he] at hk
    have hr : A.rank ≤ (P*A).rank := by
      have : Function.Surjective (A.submatrix r s).mulVec := by
        rw [mulVec_surjective_iff_isUnit, isUnit_iff_isUnit_det]
        exact isUnit_iff_ne_zero.mpr h
      rw [surjective_mulVec_iff_rank, Fintype.card_fin, he] at this
      exact this.ge.trans (rank_mul_le_left ..)
    have hl : (A * (1 - B*A)).rank ≤ (1 - P*A*Q*C).rank := by
      rw [← rank_mul_eq_of_left A P hr]
      have : P * (A * (1 - B*A)) = (1 - P*A*Q*C) * (P*A) := by
        simp [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [this]
      exact rank_mul_le_left ..
    have hb : (A * (1 - B*A)).rank ≤ ρ * A.rank :=
      (Nat.cast_le.mpr hl).trans hk
    refine ⟨B, D, fun i j => ?_, hD, hD', fun i j => ?_, ?_, ?_, ?_⟩
    · rcases insertion C r s i j with e|⟨a, b, e⟩
      · rw [show B i j = 0 from e, norm_zero]; positivity
      · rw [show B i j = C a b from e]; exact hC ..
    · rcases insertion C r s i j with e|⟨a, b, e⟩
      · rw [show B i j = 0 from e, mul_zero]; exact gaussian.zero_mem
      · rw [show B i j = C a b from e]; exact hDC ..
    · simpa only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc] using hb
    · have hh := Nat.cast_le (α := ℝ) |>.mpr
        (rank_add_rank_le_rank_mul_add_card (1 - A*B) A)
      rw [show (1 - A*B)*A = A*(1-B*A) by
        simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]] at hh
      push_cast at hh
      linarith only [hh, hb]
    · have hh := Nat.cast_le (α := ℝ) |>.mpr
        (rank_add_rank_le_rank_mul_add_card A (1 - B*A))
      push_cast at hh
      linarith only [hh, hb]

namespace Gauge
namespace Round

open Polynomial

variable {K : Type} [Field K] [NumberField K]

private theorem rough (x : K) :
    ∃ a, IsIntegral ℤ a ∧
      ∀ v : Emb K, v.base = none → v.abv (a-x) ≤ exp (fieldLoss K) := by
  let c (v : Place K) := if v.IsInf then x else 0
  have hc : Function.HasFiniteSupport c := Place.finite_isInf.subset (by
    intro v hv
    change c v ≠ 0 at hv
    change v.IsInf
    by_contra h; exact hv (ite_eq_right h))
  have := ScalarCover.assemblyStep.{0}
  obtain ⟨a, _, ha⟩ := ScalarCover.cover (Laws.light_arch (fieldLoss K))
    (fun w hw => ⟨1, by simp [arch, hw]⟩)
    (by rw [Laws.mean_arch]) c hc
  have h (v : Emb K) : v.abv (a - if v.base = none then x else 0) ≤
      exp (if v.base = none then fieldLoss K else 0) := by
    simpa [c, arch, Place.IsInf] using ha v.place
  refine ⟨a, (Emb.isIntegral_iff _).mpr (fun v hv => ?_), fun v hv => ?_⟩
  · simpa [hv] using h v
  · simpa [hv] using h v

-- Correct low coefficients descending from index k-1 to 0,
-- using the basis centered at c.
private theorem correct (f : K →+* qbar) (c : K)
    (k : ℕ) (p : K[X]) (hp : p.Monic) (hk : k ≤ p.natDegree)
    (hi : ∀ i, k ≤ i → IsIntegral ℤ (p.coeff i)) :
    ∃ q : K[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      (∀ i, IsIntegral ℤ (q.coeff i)) ∧
      ∀ (v : Emb qbar), v.base = none → ∀ z, 2 ≤ v.abv (z - f c) →
        v.abv (q.eval₂ f z - p.eval₂ f z) ≤ exp (fieldLoss K) * v.abv (z - f c) ^ k := by
  induction k generalizing p
  · exact ⟨p, hp, rfl, fun i => hi i (by omega),
      fun v _ z _ => by rw [sub_self, map_zero, pow_zero, mul_one]; positivity⟩
  rename_i k ih
  obtain ⟨a, hai, ha⟩ := rough (p.coeff k)
  let t := C (a-p.coeff k) * (X-C c)^k
  have hkt : t.natDegree ≤ k := by
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow, natDegree_X_sub_C, mul_one])
  have ht := hkt.trans_lt hk
  have hd := natDegree_add_eq_left_of_natDegree_lt ht
  obtain ⟨q, hq, hqd, hqi, hqe⟩ := ih (p+t)
    (hp.add_of_left (degree_lt_degree ht))
    (by rw [hd]; omega) (by
      intro i hi'
      rw [coeff_add]
      rcases hi'.eq_or_lt with e | h
      · subst i
        have htop : ((X-C c)^k).coeff k = 1 := by
          simpa using ((monic_X_sub_C c).pow k).coeff_natDegree
        rwa [coeff_C_mul, htop, mul_one, add_sub_cancel]
      · rw [coeff_eq_zero_of_natDegree_lt (hkt.trans_lt h), add_zero]
        exact hi i h)
  refine ⟨q, hq, hqd.trans hd, hqi, fun v hv z hz => ?_⟩
  have hpos := pow_nonneg (v.abv.nonneg (z - f c)) k
  have hstep : v.abv (t.eval₂ f z) ≤ exp (fieldLoss K) * v.abv (z - f c) ^ k := by
    rw [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_mul, map_pow]
    exact mul_le_mul_of_nonneg_right (ha (v.comap f) hv) hpos
  specialize hqe v hv z hz
  rw [eval₂_add, ← sub_sub] at hqe
  rw [← sub_add_cancel (q.eval₂ f z - p.eval₂ f z) (t.eval₂ f z), pow_succ]
  refine (v.abv.add_le ..).trans ((add_le_add hqe hstep).trans ?_)
  rw [← mul_assoc, ← mul_two]
  gcongr

private theorem divisible_choose {n j d : ℕ} (hn : 0 < n) (hj : 0 < j) (h : d*j ∣ n) :
    d ∣ n.choose j := by
  cases n with
  | zero => omega
  | succ n =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨b, hb⟩ := h
      refine ⟨b*n.choose j, mul_right_cancel₀ hj.ne' ?_⟩
      rw [← Nat.add_one_mul_choose_eq, hb]
      ring

-- Arrange an arbitrarily long head start: top coefficients already integral.
private theorem top_integer (c : K) (J : ℕ) :
    ∃ n : ℕ, 0 < n ∧ J ≤ n ∧
      ∀ i, n-J ≤ i → IsIntegral ℤ (((X-C c)^n).coeff i) := by
  obtain ⟨d, hd, _, hc⟩ := exists_nat_denom_single (-c)
  let n := d^J * J.factorial
  have hn : 0 < n := Nat.mul_pos (pow_pos hd _) (Nat.factorial_pos _)
  have hn' : J ≤ n := (Nat.self_le_factorial J).trans (Nat.le_mul_of_pos_left _ (pow_pos hd _))
  refine ⟨n, hn, hn', fun i hi => ?_⟩
  rw [sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  by_cases h : i < n
  · have hj : n - i ≤ J := by omega
    rw [← Nat.choose_symm h.le]
    obtain ⟨b, hb⟩ := divisible_choose (d := d^(n-i)) hn (Nat.sub_pos_of_lt h)
      (mul_dvd_mul (pow_dvd_pow d hj) (Nat.dvd_factorial (by omega) hj))
    rw [hb, Nat.cast_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow, mul_comm (-c)]
    exact (hc.pow _).mul (isIntegral_natCast _)
  · rw [Nat.sub_eq_zero_of_le (not_lt.mp h), pow_zero, one_mul]
    exact isIntegral_natCast _

private theorem rounded [Algebra K qbar] (c : K) :
    ∃ z : qbar, IsIntegral ℤ z ∧ ∀ v : Emb qbar, v.base = none →
      v.abv (algebraMap K qbar c - z) ≤ 2 := by
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (exp (fieldLoss K)) (by norm_num : (1:ℝ)<2)
  obtain ⟨n, hn, hjn, hi⟩ := top_integer c J
  obtain ⟨q, hq, hd, hqi, he⟩ := correct (algebraMap K qbar) c (n-J) ((X-C c)^n)
    ((monic_X_sub_C c).pow _) (by rw [natDegree_pow, natDegree_X_sub_C]; omega) hi
  rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hd
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero qbar q (by
    rw [degree_eq_natDegree hq.ne_zero, hd]; exact_mod_cast hn.ne')
  refine ⟨z, ?_, fun v hv => ?_⟩
  · obtain ⟨p, hp, _, hm⟩ := lifts_and_natDegree_eq_and_monic
      (f := algebraMap (integralClosure ℤ K) K)
      (q.lifts_iff_coeff_lifts.mpr (fun i => ⟨⟨_, hqi i⟩, rfl⟩)) hq
    exact isIntegral_trans (A := integralClosure ℤ K) z ⟨p, hm, by
      change (aeval z) p = 0
      rw [← aeval_map_algebraMap K, hp, hz]⟩
  · rw [← neg_sub, AbsoluteValue.map_neg]
    by_contra! h
    specialize he v hv z h.le
    rw [show q.eval₂ (algebraMap K qbar) z = 0 from hz, zero_sub, AbsoluteValue.map_neg,
      eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, map_pow] at he
    refine he.not_gt ((mul_lt_mul_of_pos_right
      (hJ.trans_le (pow_le_pow_left₀ (by norm_num) h.le J))
      (pow_pos (by linarith) _)).trans_eq ?_)
    rw [← pow_add, Nat.add_sub_of_le hjn]

end Round

open IntermediateField in
/-- Archimedean rounding in all conjugates.
Proof uses polynomials with a long gap and controlled
low coefficients after translating to the target. -/
theorem exists_integral_round (x : qbar) :
    ∃ z : qbar, IsIntegral ℤ z ∧ ∀ v : Emb qbar, v.base = none → v.abv (x-z) ≤ 2 := by
  have : NumberField ℚ⟮x⟯ :=
    { to_finiteDimensional := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x) }
  exact Round.rounded (K := ℚ⟮x⟯) ⟨x, mem_adjoin_simple_self ℚ x⟩

private theorem absolute_props : Clipping.Properties qbar where
  round c := by
    obtain ⟨z, hz, h⟩ := exists_integral_round c
    exact ⟨z, (Emb.isIntegral_iff z).mp hz, fun v hv => (h v hv).trans (by norm_num)⟩
  box y := by
    have := ScalarCover.assemblyStep.{0}
    obtain ⟨d, hd, h⟩ := exists_absolute_coordinates
      (Set.finite_range (fun o => Option.elim o 1 y))
      (show affineHeight y < affineHeight y + 2 by linarith)
    exact ⟨d, hd, fun v j => h v (some j)⟩

private theorem weaken_clip {H n ε : ℝ} (h : 0 ≤ H) (hn : 0 ≤ n) (he : 0 < ε) :
    20 * (H + log (n+1) + 1) / ε ≤ 100 * (H + log (n+1) + 1) / ε := by
  have : 0 ≤ log (n+1) := log_nonneg (by linarith)
  gcongr; norm_num

theorem AbsoluteClip.assemblyStep : AbsoluteClip.{u, v, w} where
  graph p q hp hi _ _ hε hε' hH hc := by
    have := absolute_props
    obtain ⟨A, B, hs, hr, h⟩ := Clipping.graph p q hp hi hε hε' hH hc
    exact ⟨A, B, hs, hr, h.trans (weaken_clip hH (by positivity) hε)⟩
  columns A _ _ hε hε' hH hc := by
    have := absolute_props
    obtain ⟨B, hr, h⟩ := Clipping.columns A hε hε' hH hc
    exact ⟨B, hr, h.trans (weaken_clip hH (by positivity) hε)⟩

end Gauge

end OAI.NumberTheory.Transcendence.Arith
