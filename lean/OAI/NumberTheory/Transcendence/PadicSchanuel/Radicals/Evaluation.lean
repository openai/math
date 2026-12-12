module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals.SmallDivisors
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Evaluating cyclic radical products

We specialize the formal cyclic radical products in complete valued fields,
using absolute summability of the coefficientwise substitutions. The
archimedean specialization gives bounds on their coefficients.
-/
-- For the concrete completion idiom compare `Arith.Place.Defs`.

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals

open PowerSeries
open Filter Topology

/-! ## Coefficientwise Cauchy products with absolute summability -/

variable {K : Type} [NormedField K]

private def Conv (f : ℕ → K) (x : K) : Prop :=
  Summable (fun h => ‖f h‖) ∧ HasSum f x

private lemma Conv.conv [CompleteSpace K] {f g : ℕ → K} {x y : K}
    (hf : Conv f x) (hg : Conv g y) :
    Conv (fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) (x*y) := by
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hf.1 hg.1
  refine ⟨h, ?_⟩
  rw [← hf.2.tsum_eq, ← hg.2.tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.1 hg.1]
  exact h.of_norm.hasSum

private lemma Conv.single {f : ℕ → K} (i : ℕ) (hf : ∀ j ≠ i, f j = 0) :
    Conv f (f i) :=
  ⟨(hasSum_single i (f := fun j => ‖f j‖) (by simp +contextual [hf])).summable,
   hasSum_single i hf⟩

private lemma Conv.add {f g : ℕ → K} {x y : K} (hf : Conv f x) (hg : Conv g y) :
    Conv (fun h => f h + g h) (x+y) :=
  ⟨(hf.1.add hg.1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le ..),
   hf.2.add hg.2⟩

private lemma Conv.sum {ι : Type} {s : Finset ι} {f : ι → ℕ → K} {x : ι → K}
    (h : ∀ k ∈ s, Conv (f k) (x k)) :
    Conv (fun n => ∑ k ∈ s, f k n) (∑ k ∈ s, x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Conv]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

private def Reaches (σ : ℂ →+* K) (u f : ℂ⟦X⟧) (g : K⟦X⟧) : Prop :=
  ∀ i, Conv (fun h => σ (coeff h f * coeff i (u ^ h))) (coeff i g)

variable {σ : ℂ →+* K} {u f f' : ℂ⟦X⟧} {g g' : K⟦X⟧}

private lemma Reaches.unique (h : Reaches σ u f g) (h' : Reaches σ u f g') : g = g' := by
  ext i; exact (h i).2.unique (h' i).2

private lemma Reaches.one : Reaches σ u 1 1 := by
  intro i
  have eq : coeff i (1 : K⟦X⟧) = σ (coeff 0 1 * coeff i (u ^ 0)) := by
    rw [pow_zero, coeff_zero_eq_constantCoeff_apply, map_one constantCoeff, one_mul,
        ← coeff_map, map_one (PowerSeries.map σ)]
  rw [eq]
  exact Conv.single 0 (fun j hj => by rw [coeff_one, ite_eq_right hj, zero_mul, map_zero])

private lemma Reaches.var : Reaches σ u X (PowerSeries.map σ u) := by
  intro i
  have eq : coeff i (PowerSeries.map σ u) = σ (coeff 1 X * coeff i (u ^ 1)) := by simp
  rw [eq]
  exact Conv.single 1 (fun j hj => by rw [coeff_X, ite_eq_right hj, zero_mul, map_zero])

private lemma Reaches.add (h : Reaches σ u f g) (h' : Reaches σ u f' g') :
    Reaches σ u (f+f') (g+g') := by
  intro i
  simp only [map_add, add_mul]
  exact (h i).add (h' i)

private lemma Reaches.rescale {a : ℂ} (h : Reaches σ (C a * u) f g) :
    Reaches σ u (PowerSeries.rescale a f) g := by
  intro i
  simpa only [coeff_rescale, mul_comm (_ ^ _) (coeff _ f), mul_assoc, mul_pow,
    ← map_pow, coeff_C_mul] using h i

private lemma Reaches.mul [CompleteSpace K]
    (h : Reaches σ u f g) (h' : Reaches σ u f' g') :
    Reaches σ u (f*f') (g*g') := by
  intro i
  rw [coeff_mul (φ := g)]
  convert Conv.sum (fun p (_ : p ∈ Finset.antidiagonal i) => (h p.1).conv (h' p.2)) using 1
  funext n
  rw [Finset.sum_comm, coeff_mul, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.mp hp, pow_add, coeff_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← map_mul, mul_mul_mul_comm]

private lemma Reaches.prod [CompleteSpace K] {ι : Type} {s : Finset ι}
    {f : ι → ℂ⟦X⟧} {g : ι → K⟦X⟧} (h : ∀ b, Reaches σ u (f b) (g b)) :
    Reaches σ u (∏ b ∈ s, f b) (∏ b ∈ s, g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reaches.one
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

/-! ## Coefficient absolute summability -/

variable {v : AbsoluteValue ℂ ℝ}

private lemma growth {r : ℝ} (hr : v (constantCoeff u) < r) (i : ℕ) :
    ∃ C : ℝ, ∀ h : ℕ, v (coeff i (u ^ h)) ≤ C * r ^ h := by
  have rr := (v.nonneg _).trans_lt hr
  induction i using Nat.strong_induction_on with
  | h i ih =>
    choose! A a using ih
    let B := ∑ j ∈ Finset.range i, A j * v (coeff (i-j) u)
    let C := max (v (coeff i 1)) (B / (r - v (constantCoeff u)))
    have bc : B + C * v (constantCoeff u) ≤ C * r := by
      rw [← le_sub_iff_add_le, ← mul_sub, ← div_le_iff₀ (by exact sub_pos.mpr hr)]
      exact le_max_right ..
    refine ⟨C, ?_⟩
    intro h
    induction h with
    | zero => rw [pow_zero,pow_zero,mul_one]; exact le_max_left ..
    | succ h jh =>
      rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun j k => coeff j (u ^ h) * coeff k u) i,
        Finset.sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
      apply (v.add_le ..).trans
      calc
        _ ≤ B * r^h + (C * v (constantCoeff u)) * r^h := by
          apply add_le_add
          · apply (v.sum_le ..).trans
            unfold B
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun j hj => ?_
            rw [map_mul, mul_right_comm (A j)]
            exact mul_le_mul_of_nonneg_right (a j (Finset.mem_range.mp hj) h) (v.nonneg _)
          · rw [map_mul, mul_right_comm C]
            exact mul_le_mul_of_nonneg_right jh (v.nonneg _)
        _ ≤ C * r * r^h := by
          rw [← add_mul]; gcongr
        _ = _ := by ring

private lemma hasSum_arch {x : ℂ} (hx : ‖x‖ < 1) (q : ℚ) :
    HasSum (fun h => coeff h (PowerSeries.binomialSeries ℂ q) * x ^ h)
      ((1+x) ^ (q:ℂ)) := by
  have hx' : x ∈ Metric.eball (0:ℂ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hx
  convert! (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (q:ℂ))).hasSum hx' using 1
  · funext h
    rw [binomialSeries_apply, binomialSeries_coeff, Rat.smul_def, mul_one]
    rw [show ((Ring.choose q h : ℚ) : ℂ) = Ring.choose (q:ℂ) h from Ring.map_choose (Rat.castHom ℂ) q h]
    simp
  · simp

variable {N : ℕ} [NeZero N]

private noncomputable abbrev B (N : ℕ) (j : ℤ) := PowerSeries.binomialSeries ℂ ((j:ℚ)/N)

private lemma finite_B (hv : IsNonarchimedean v) (hn : v N = 1) (j : ℤ) (h : ℕ) :
    v (coeff h (B N j)) ≤ 1 := by
  rw [binomialSeries_coeff, Rat.smul_def, mul_one]
  simpa [hn] using finite_choose (N := N) hv j h

private lemma sum_B (hv : Tame N v) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (j : ℤ) :
    Summable (fun h => v (coeff h (B N j)) * r ^ h) := by
  rcases hv with hv|⟨hv,hn⟩
  · have hr : ‖(r:ℂ)‖ < 1 := by simpa [abs_of_pos r0] using r1
    simpa only [hv, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos r0]
      using (hasSum_arch hr ((j:ℚ)/N)).summable.norm
  · exact (summable_geometric_of_lt_one r0.le r1).of_nonneg_of_le
      (fun _ => mul_nonneg (v.nonneg _) (by positivity))
      (fun h => mul_le_of_le_one_left (by positivity) (finite_B hv hn j h))

private lemma reached_B [CompleteSpace K] (hv : Tame N v) (hσ : ∀ z, ‖σ z‖ = v z)
    (hu : v (constantCoeff u) < 1) (j : ℤ) :
    ∃ g, Reaches σ u (B N j) g := by
  obtain ⟨r,rr,r1⟩ := exists_between hu
  have sum := sum_B hv ((v.nonneg _).trans_lt rr) r1 j
  let t i h := σ (coeff h (B N j) * coeff i (u ^ h))
  refine ⟨mk (fun i => ∑' h, t i h), fun i => ?_⟩
  obtain ⟨c,hc⟩ := growth rr i
  have ht : Summable (fun h => ‖t i h‖) := by
    refine (sum.mul_left c).of_nonneg_of_le (fun _ => norm_nonneg _) (fun h => ?_)
    unfold t
    rw [hσ, map_mul, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (hc h) (v.nonneg _)
  rw [coeff_mk]
  exact ⟨ht, ht.of_norm.hasSum⟩

/-! ## Identifying evaluations by branch -/

private lemma branch_cc (hσ : ∀ z, ‖σ z‖ = v z) {z r : ℂ} {c : K}
    (hr : Branch N v z r)
    (hc : HasSum (fun h => σ (coeff h (B N 1) * z ^ h)) c)
    (hcN : c ^ N = σ r ^ N) :
    c = σ r := by
  rcases hr.tame with hv|⟨hv,hn⟩
  · have con : Continuous σ := by
      apply Isometry.continuous
      exact Isometry.of_dist_eq (fun x y => by
        rw [dist_eq_norm, ← map_sub, hσ, hv, dist_eq_norm])
    have hz : ‖z‖ < 1 := (hv _).symm.trans_lt hr.small
    have h := hasSum_arch hz ((↑(1:ℤ):ℚ)/N)
    rw [Complex.cpow_def_of_ne_zero (plus_ne hr.small)] at h
    push_cast only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] at h
    rw [show Complex.log (1+z) * ((↑(1:ℤ):ℂ)/N) = Complex.log (1+z) / N by simp [div_eq_mul_inv],
        ← hr.arch hv] at h
    exact hc.unique (h.map σ con)
  · -- Pass to the limit in the power isometry.
    let t (m : ℕ) := ∑ h ∈ Finset.range m, coeff h (B N 1) * z ^ h
    have ht (m : ℕ) : v (t (m+1) - 1) < 1 := by
      induction m with
      | zero => simp [t, B]
      | succ m ih =>
        unfold t
        rw [Finset.sum_range_succ, add_sub_right_comm]
        refine (hv _ _).trans_lt (max_lt ih ?_)
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left (pow_nonneg (v.nonneg _) _)
          (finite_B hv hn ..)).trans_lt (pow_lt_one₀ (v.nonneg _) hr.small (by omega))
    have ht' : Tendsto (fun m => σ (t m)) atTop (𝓝 c) := by
      simpa [t, map_sum] using hc.tendsto_sum_nat
    have eq : ‖c - σ r‖ = ‖c ^ N - σ r ^ N‖ := by
      refine tendsto_nhds_unique_of_eventuallyEq (ht'.sub_const (σ r)).norm
        ((ht'.pow N).sub_const _).norm ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [← map_sub, hσ, ← map_pow, ← map_pow, ← map_sub, hσ]
      exact (near_pow_sub hv hn (ht m) (hr.finite hv)).symm
    rwa [hcN, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at eq

private lemma reaches_factor [CompleteSpace K]
    (hσ : ∀ z, ‖σ z‖ = v z)
    {w : (ℂ⟦X⟧)ˣ}
    (hw : (w:ℂ⟦X⟧) ^ N = 1 + u)
    (hb : Branch N v (constantCoeff u) (constantCoeff w.val)) (j : ℤ) :
    Reaches σ u (B N j) (PowerSeries.map σ ((w ^ j).val)) := by
  choose g hg using reached_B hb.tame hσ hb.small
  have add (k l) : g (k+l) = g k * g l := by
    refine (hg _).unique ?_
    rw [show B N (k+l) = B N k * B N l by simp [B, add_div]]
    exact (hg k).mul (hg l)
  have zero : g 0 = 1 := by
    refine (hg _).unique ?_
    rw [show B N 0 = 1 by simp [B]]
    exact .one
  have ncast (n : ℕ) : g n = g 1 ^ n := by
    induction n with
    | zero => simp [zero]
    | succ n ih => rw [pow_succ, Nat.cast_succ, add, ih]
  have Npow : g 1 ^ N = (PowerSeries.map σ w.val) ^ N := by
    rw [← ncast, ← map_pow, hw, map_add, map_one]
    refine (hg _).unique ?_
    rw [show B N N = 1 + X by
      have hN : (N:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
      unfold B
      rw [Int.cast_natCast, div_self hN]
      simpa using (binomialSeries_nat (A := ℂ) (R := ℚ) 1)]
    exact Reaches.one.add .var
  have e : constantCoeff (PowerSeries.map σ w.val) = σ (constantCoeff w.val) := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using coeff_map σ 0 w.val
  have cc : constantCoeff (g 1) = σ (constantCoeff w.val) := by
    apply branch_cc hσ hb
    · simpa only [coeff_zero_eq_constantCoeff_apply, map_pow] using (hg 1 0).2
    · simpa only [map_pow,e] using congrArg constantCoeff Npow
  let _ : CharZero K := ⟨fun m n h => Nat.cast_injective (R := ℂ) (σ.injective (by simpa using h))⟩
  have gw : g 1 = PowerSeries.map σ w.val := by
    refine eq_of_pow ?_ ?_ Npow
    · exact cc.trans e.symm
    · rw [cc]
      exact (map_ne_zero _).mpr hb.ne
  suffices g j = PowerSeries.map σ ((w^j).val) from this ▸ hg j
  cases j with
  | ofNat n =>
    change g (n:ℤ) = _
    rw [ncast, gw]
    simp
  | negSucc n =>
    change g (-(↑(n+1):ℤ)) = PowerSeries.map σ ((w^(-(↑(n+1):ℤ))).val)
    rw [zpow_neg, zpow_natCast]
    generalize n+1 = m
    calc
      _ = g (-↑m) * PowerSeries.map σ ((w^m).val * ((w^m)⁻¹).val) := by
        rw [Units.mul_inv, map_one, mul_one]
      _ = _ := by
        rw [map_mul, Units.val_pow_eq_pow_val, map_pow, ← gw, ← ncast,
            ← mul_assoc, ← add, neg_add_cancel, zero, one_mul]

private lemma limit_v {F : ℕ → ℂ} {x : ℂ}
    (hs : ∀ {K : Type} [NormedField K] [CompleteSpace K] (σ : ℂ →+* K),
      (∀ z, ‖σ z‖ = v z) → HasSum (fun h => σ (F h)) (σ x)) :
    Tendsto (fun m => v ((∑ h ∈ Finset.range m, F h) - x)) atTop (𝓝 0) := by
  let σ : ℂ →+* v.Completion :=
    UniformSpace.Completion.coeRingHom.comp (WithAbs.equiv v).symm.toRingHom
  have hσ (z) : ‖σ z‖ = v z :=
    UniformSpace.Completion.norm_coe (WithAbs.toAbs v z)
  simpa only [← hσ, map_sum, map_sub, dist_eq_norm] using
    (tendsto_iff_dist_tendsto_zero.mp (hs σ hσ).tendsto_sum_nat)

public lemma Branch.eval {z r : ℂ} (hr : Branch N v z r) (j : ℤ) :
    Tendsto (fun m => v ((∑ h ∈ Finset.range m, ((Ring.choose ((j:ℚ)/N) h : ℚ) : ℂ) * z ^ h)
      - r ^ j)) atTop (𝓝 0) := by
  apply limit_v
  intro K _ _ σ hσ
  let r' := Units.mk0 r hr.ne
  let w := (Units.map PowerSeries.C.toMonoidHom) r'
  have hw : w.val = C r := rfl
  have e : w.val ^ N = 1 + C z := by rw [hw, ← map_pow, hr.pow, map_add, map_one C]
  have e' : (w ^ j).val = C (r ^ j) := by
    unfold w; rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]
    rfl
  have hh := (reaches_factor hσ e
    (by rw [hw, constantCoeff_C, constantCoeff_C]; exact hr) j 0).2
  rw [coeff_map, e'] at hh
  simpa only [B, binomialSeries_coeff, Rat.smul_def, mul_one, coeff_zero_eq_constantCoeff_apply,
    map_pow, constantCoeff_C] using hh

public lemma eval_cyclicRadicalProduct (ζ : ℂ) (j : ZMod N → ℤ) {z : ℂ} {t : ℂ⟦X⟧}
    (ht : constantCoeff t = 1)
    (w : ZMod N → (ℂ⟦X⟧)ˣ)
    (hw : ∀ b, (w b).val ^ N = 1 + C (-(ζ ^ (-b).val) * z) * t)
    (hb : ∀ b, Branch N v (-(ζ ^ (-b).val) * z) (constantCoeff (w b).val))
    (i : ℕ) :
    Tendsto (fun m => v
      ((∑ h ∈ Finset.range m, coeff h (cyclicRadicalProduct ζ j) * z ^ h * coeff i (t ^ h))
        - coeff i (∏ b, w b ^ j b).val)) atTop (𝓝 0) := by
  apply limit_v
  intro K _ _ σ hσ
  have h : Reaches σ (C z * t) (cyclicRadicalProduct ζ j) (PowerSeries.map σ (∏ b, w b ^ j b).val) := by
    change Reaches _ _ _ (PowerSeries.map σ (Units.coeHom _ _))
    rw [map_prod, map_prod, cyclicRadicalProduct]
    refine Reaches.prod ?_
    intro b
    apply Reaches.rescale
    rw [← mul_assoc, ← map_mul]
    apply reaches_factor hσ (hw b)
    rw [map_mul, constantCoeff_C, ht, mul_one]
    exact hb b
  have hi := (h i).2
  rw [coeff_map] at hi
  simpa only [mul_pow, ← map_pow C, coeff_C_mul, mul_assoc] using hi

/-! ## Archimedean envelope -/

private lemma summable_cyclicRadicalProduct {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (j : ZMod N → ℤ) {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    Summable (fun h => ‖coeff h (cyclicRadicalProduct ζ j)‖ * r ^ h) := by
  let v := NormedField.toAbsoluteValue ℂ
  have hv : Tame N v := Or.inl (fun _ => rfl)
  let σ := RingHom.id ℂ
  have hσ : ∀ y, ‖σ y‖ = v y := fun _ => rfl
  have one : v ζ = 1 := abs_primitive hζ v
  have hr : v (r : ℂ) = r := by
    change ‖(r:ℂ)‖ = _
    simp [abs_of_pos r0]
  have factor (b : ZMod N) : ∃ g, Reaches σ (C (r:ℂ))
      (PowerSeries.rescale (-(ζ ^ (-b).val)) (B N (j b))) g := by
    have h : v (constantCoeff (C (-(ζ ^ (-b).val)) * C (r:ℂ))) < 1 := by
      rwa [map_mul, constantCoeff_C, constantCoeff_C, map_mul, v.map_neg, hr,
        map_pow, one, one_pow, one_mul]
    obtain ⟨g,hg⟩ := reached_B hv hσ h (j b)
    exact ⟨g, hg.rescale⟩
  choose g hg using factor
  have all : Reaches σ (C (r:ℂ)) (cyclicRadicalProduct ζ j) (∏ b, g b) :=
    Reaches.prod hg
  change Summable (fun h => v (coeff h (cyclicRadicalProduct ζ j)) * r ^ h)
  simpa only [hσ, coeff_zero_eq_constantCoeff_apply, map_pow,
    constantCoeff_C, map_mul, norm_mul, norm_pow, hr] using (all 0).1

/-- Uniform in bounded character data. No explicit size of the intercept needed. -/
public lemma norm_coeff_cyclicRadicalProduct_le (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (ζ : ℂ), IsPrimitiveRoot ζ N →
      ∀ j : ZMod N → ℤ, (∀ b, |j b| ≤ N) →
      ∀ h : ℕ, ‖coeff h (cyclicRadicalProduct ζ j)‖ ≤ A * Real.exp ((h:ℝ)/N) := by
  let J := {j : ZMod N → ℤ | ∀ b, j b ∈ Set.Icc (-(N:ℤ)) (N:ℤ)}
  have hJ : Set.Finite J := Set.Finite.pi' (fun _ => Set.finite_Icc ..)
  let Z := Polynomial.nthRootsFinset N (1:ℂ)
  let r := Real.exp (-1 / N)
  let F (p : ℂ × (ZMod N → ℤ)) := ∑' h, ‖coeff h (cyclicRadicalProduct p.1 p.2)‖ * r ^ h
  obtain ⟨A,hA⟩ := ((Z.finite_toSet.prod hJ).image F).bddAbove
  refine ⟨max 1 A, le_max_left .., ?_⟩
  intro ζ hζ j hj h
  have hj' : j ∈ J := fun b => abs_le.mp (hj b)
  have hz : ζ ∈ Z := (Polynomial.mem_nthRootsFinset (NeZero.pos N) _).mpr hζ.pow_eq_one
  have r0 : 0 < r := Real.exp_pos _
  have r1 : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by simp) (by exact_mod_cast NeZero.pos N))
  rw [show Real.exp ((h:ℝ)/N) = (r^h)⁻¹ by
        unfold r
        rw [← Real.exp_nat_mul, ← Real.exp_neg]
        congr 1; ring,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact ((summable_cyclicRadicalProduct hζ j r0 r1).le_tsum h (by intros; positivity)).trans
    ((show F (ζ,j) ≤ A from hA ⟨(ζ,j), ⟨hz, hj'⟩, rfl⟩).trans (le_max_right ..))

end OAI.NumberTheory.Transcendence.PadicSchanuel.Radicals
