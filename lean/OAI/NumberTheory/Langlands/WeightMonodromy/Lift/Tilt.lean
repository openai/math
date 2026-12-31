module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Reduction
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Frob
public import OAI.NumberTheory.Langlands.TiltOfCp

/-!
# Twisting the tilt

An arithmetic point of depth at least two acts isometrically on
the tilt, by lifting its action on compatible powers mod `p`.
In fact compatibility holds to the point's whole depth.
Here we need not even assume the point fixes unramified integers.

* `Thick.tilt` is this action for a ring map `O → O/p^h`.
* `Tube.flat` specializes it to tube points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

abbrev Flat (p : ℕ) [Fact p.Prime] := Tilt p (Cp p)
abbrev OF (p : ℕ) [Fact p.Prime] := ↥(integers (Flat p))

lemma val_le {x : Flat p} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x.val n‖ ≤ 1 := by
  by_contra! hn
  have hh := one_lt_pow₀ hn (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have eq := Tilt.val_pow_p_pow x n 0
  rw [zero_add] at eq
  rw [← norm_pow, eq, Tilt.norm_val_zero] at hh
  exact hx.not_gt hh

namespace Thick

variable {h : ℕ}

/-- Evaluation coordinates on the integral tilt. -/
def coord (n : ℕ) : OF p →*₀ O p where
  toFun x := ⟨(x : Flat p).val n, val_le x.prop n⟩
  map_zero' := Subtype.ext (Tilt.val_zero _)
  map_one' := Subtype.ext (Tilt.val_one _)
  map_mul' _ _ := Subtype.ext (Tilt.val_mul ..)

lemma coord_pow (n : ℕ) (x : OF p) : coord (n+1) x ^ p = coord n x :=
  Subtype.ext (Tilt.val_pow_p ..)

lemma coord_add (n : ℕ) (x y : OF p) :
    dist (coord n (x + y) : Cp p) ((coord n x : Cp p) + coord n y) ≤ radius p 1 := by
  rw [dist_eq_norm, radius_one]
  exact (Tilt.norm_val_add_sub_le ..).trans (mul_le_of_le_one_right (prime_inv_pos p).le
    (max_le (val_le x.prop n) (val_le y.prop n)))

lemma coord_ext {x y : OF p}
    (hxy : ∀ n, red 1 (coord n x) = red 1 (coord n y)) : x = y := by
  ext n
  by_contra hn
  obtain ⟨m, hm⟩ := (radius_small p 1 (dist_pos.mpr hn)).exists
  rw [one_mul] at hm
  apply hm.not_ge
  rw [← Tilt.val_pow_p_pow x.val m n, ← Tilt.val_pow_p_pow y.val m n]
  exact (frob_close (val_le x.prop _) (red_eq.mp (hxy _)) m).trans
    ((radius_strictAnti p).antitone (Nat.le_succ _))

lemma exists_coord (hh : 1 ≤ h) (z : ℕ → Thick p h)
    (hz : ∀ n, z (n+1) ^ p = z n) :
    ∃ x : OF p, ∀ n, red h (coord n x) = z n := by
  choose b hb using fun n => red_surjective (z n)
  let f (n m : ℕ) := b (n + m) ^ (p ^ m)
  have hf n m : red h (f n m) = z n := by
    rw [map_pow, hb]
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', pow_mul, ← Nat.add_assoc, hz, ih]
  have cauchy (n : ℕ) : CauchySeq (f n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := (radius_small p 1 hε).exists
    rw [one_mul] at hm
    refine ⟨m, ?_⟩
    rintro _ h'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
    have hd := red_eq.mp ((hf (n+m) k).trans (hb _).symm)
    rw [show f n (m+k) = f (n+m) k ^ (p ^ m) by
      simp only [f, ← pow_mul, pow_add, mul_comm, Nat.add_assoc]]
    exact (frob_close (O_norm_le _) (hd.trans ((radius_strictAnti p).antitone hh)) m).trans_lt
      (((radius_strictAnti p).antitone (Nat.le_succ m)).trans_lt hm)
  choose a ha using fun n => cauchySeq_tendsto_of_complete (cauchy n)
  have eq (n : ℕ) : a (n+1) ^ p = a n := by
    apply tendsto_nhds_unique ((ha (n+1)).pow p)
    refine ((tendsto_add_atTop_iff_nat 1).mpr (ha n)).congr' ?_
    filter_upwards with m
    simp only [f, pow_succ, ← pow_mul, Nat.add_assoc, Nat.add_comm 1]
  let x : Flat p := ⟨fun n => a n, fun n => congrArg Subtype.val (eq n)⟩
  refine ⟨⟨x, by rw [mem_integers, ← Tilt.norm_val_zero]; exact (a 0).prop⟩, fun n => ?_⟩
  rw [← hb]
  have lim : a n ∈ Metric.closedBall (b n) (radius p h) :=
    Metric.isClosed_closedBall.mem_of_tendsto (ha n) (Eventually.of_forall fun m =>
      red_eq.mp ((hf n m).trans (hb _).symm))
  exact red_eq.mpr lim

variable (hh : 1 < h) (g : O p →+* Thick p h)

include hh in
private lemma lift_integral :
    ∃ f : OF p →+* OF p, ∀ x n, red h (coord n (f x)) = g (coord n x) := by
  choose f hf using fun x => exists_coord hh.le (fun n => g (coord n x))
    (fun n => by rw [← map_pow, coord_pow])
  let r : Thick p h →+* Thick p 1 := lift (red 1) (pow_eq_zero_of_le hh.le pow_zero)
  let k := r.comp g
  have hf' x n : red 1 (coord n (f x)) = k (coord n x) := by
    change _ = r (g _)
    rw [← hf]
    exact (lift_red ..).symm
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩, hf⟩
  · apply coord_ext; intro n; rw [hf', map_one, map_one, map_one]
  · intro x y; apply coord_ext; intro n
    change red 1 (coord n (f (x * y))) = red 1 (coord n (f x * f y))
    simp only [map_mul, hf']
  · apply coord_ext; intro n
    change red 1 (coord n (f 0)) = _
    rw [hf', map_zero, map_zero, map_zero]
  · intro x y; apply coord_ext; intro n
    change red 1 (coord n (f (x + y))) = red 1 (coord n (f x + f y))
    have hq (q : O p →+* Thick p 1) a b : q (coord n (a+b)) = q (coord n a) + q (coord n b) :=
      (map_close q pow_zero (coord_add n a b)).trans (map_add ..)
    rw [hf', hq, hq, hf', hf']

private lemma squeeze {x y r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hxy : ∀ n : ℕ, x ^ n * r ≤ y ^ n) : x ≤ y := by
  by_contra! hn
  obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one hr ((div_lt_one hx).mpr hn)
  rw [div_pow, div_lt_iff₀ (pow_pos hx _), mul_comm] at h
  exact not_lt.mpr (hxy n) h

private lemma isonorm {K : Type} [NormedField K] [IsUltrametricDist K]
    (f : integers K →+* integers K) (c : integers K)
    (hc : 0 < ‖c‖) (hlt : ‖c‖ < 1) (hfc : ‖f c‖ = ‖c‖)
    (x : integers K) : ‖f x‖ = ‖x‖ := by
  have mono : ∀ a b : integers K, 0 < ‖b‖ → ‖a‖ ≤ ‖b‖ → ‖f a‖ ≤ ‖f b‖ := by
    intro a b hb hab
    let d : integers K := ⟨(a : K) / b, by
      rw [mem_integers, norm_div]
      exact (div_le_one hb).mpr hab⟩
    have hb0 : (b : K) ≠ 0 := norm_pos_iff.mp (show 0 < ‖(b : K)‖ from hb)
    have e : a = d * b := Subtype.ext (div_mul_cancel₀ _ hb0).symm
    rw [e, map_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (f d).prop
  by_cases hx : x = 0
  · rw [hx, map_zero]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have both (n : ℕ) : ‖x‖ ^ n * ‖c‖ ≤ ‖f x‖ ^ n ∧ ‖f x‖ ^ n * ‖c‖ ≤ ‖x‖ ^ n := by
    have hn : 0 < ‖x ^ n‖ := by rw [norm_pow]; exact pow_pos hx0 _
    obtain ⟨k, hl, hu⟩ := exists_nat_pow_near_of_lt_one hn (x ^ n).prop hc hlt
    rw [← norm_pow] at hl hu
    have hl' := mono _ _ hn hl.le
    have hu' := mono _ _ (by rw [norm_pow]; exact pow_pos hc _) hu
    simp only [map_pow, norm_pow, hfc] at hl hl' hu hu'
    rw [pow_succ] at hl hl'
    exact ⟨(mul_le_mul_of_nonneg_right hu hc.le).trans hl',
      (mul_le_mul_of_nonneg_right hu' hc.le).trans hl.le⟩
  have h := squeeze hx0 hc fun n => (both n).1
  exact le_antisymm (squeeze (hx0.trans_le h) hc fun n => (both n).2) h

lemma norm_same {x y : Cp p} (hd : dist x y < ‖y‖) : ‖x‖ = ‖y‖ := by
  rw [← dist_zero_left] at hd
  rw [← dist_zero_left y, ← dist_zero_right x]
  by_contra hn
  have e : dist x y = max (dist x 0) (dist 0 y) := by
    apply IsUltrametricDist.dist_eq_max_of_dist_ne_dist
    exact hn
  rw [e] at hd
  exact hd.not_ge (le_max_right ..)

include hh

lemma exists_tilt :
    ∃ F : Flat p →+* Flat p, (∀ x, ‖F x‖ = ‖x‖) ∧
      ∀ x : OF p, ∃ y : OF p, F x = y ∧ ∀ n, red h (coord n y) = g (coord n x) := by
  obtain ⟨f, hf⟩ := lift_integral hh g
  let c : OF p := Tilt.pFlat p
  have hc : ‖c‖ = (p : ℝ)⁻¹ := Tilt.norm_pFlat p
  have ec : coord 0 c = p := Subtype.ext
    ((Tilt.sharp_pFlat p).trans (map_natCast (integers (Cp p)).subtype p).symm)
  have hn : ∀ x, ‖f x‖ = ‖x‖ := by
    refine isonorm f c (hc.trans_gt (prime_inv_pos p)) (hc.trans_lt (prime_inv_lt p)) ?_
    change ‖(f c : Flat p)‖ = ‖(c : Flat p)‖
    rw [← Tilt.norm_val_zero, ← Tilt.norm_val_zero (c : Flat p)]
    apply norm_same
    rw [Tilt.norm_val_zero]
    have e : red h (coord 0 (f c)) = red h (coord 0 c) := by
      rw [hf, ec, map_natCast, map_natCast]
    exact (red_eq.mp e).trans_lt ((radius_lt p hh).trans_eq hc.symm)
  let φ : OF p →+* Flat p := (integers _).subtype.comp f
  have hi : Function.Injective φ :=
    (AddMonoidHomClass.isometry_of_norm φ hn).injective
  refine ⟨IsFractionRing.lift hi, ?_, ?_⟩
  · intro x
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (OF p) x
    rw [map_div₀, norm_div, norm_div, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    change ‖f a‖ / ‖f b‖ = ‖a‖ / ‖b‖
    rw [hn, hn]
  · exact fun x => ⟨f x, IsFractionRing.lift_algebraMap hi x, hf x⟩

/-- Action on the tilt. -/
def tilt : Flat p →+* Flat p :=
  (exists_tilt hh g).choose

lemma norm_tilt (x : Flat p) : ‖tilt hh g x‖ = ‖x‖ :=
  (exists_tilt hh g).choose_spec.1 x

lemma matches_tilt (x : Flat p) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∃ hy : ‖(tilt hh g x).val n‖ ≤ 1,
      red h ⟨_, hy⟩ = g ⟨_, val_le hx n⟩ := by
  obtain ⟨y, e, hm⟩ := (exists_tilt hh g).choose_spec.2 ⟨x, hx⟩
  rw [show tilt hh g x = y from e]
  exact ⟨val_le y.prop n, hm n⟩

end Thick

namespace Tube

variable (y : Tube p)

/-- Tilt action of a tube point. -/
def flat : Flat p →+* Flat p :=
  Thick.tilt y.deep y.act

lemma norm_flat (x : Flat p) : ‖y.flat x‖ = ‖x‖ :=
  Thick.norm_tilt _ _ _

lemma rep_flat {x : Flat p} (hx : ‖x‖ ≤ 1) (n : ℕ) :
    y.Rep ⟨x.val n, val_le hx n⟩ ((y.flat x).val n) := by
  obtain ⟨hy, e⟩ := Thick.matches_tilt y.deep y.act x hx n
  exact ⟨hy, e.symm⟩

end Tube

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
