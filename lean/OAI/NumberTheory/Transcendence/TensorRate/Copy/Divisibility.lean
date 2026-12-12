module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Bounds

/-!
# Divisible errors

Precision bounds from divisibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical
open Filter Topology

variable {K I X : Type} [RCLike K]
  {m : Mode} {d h q : ℕ} {a b : ℤ} {x y : K}

lemma Valid.two (hd : Valid (some d)) : 2 ≤ d := hd.1
lemma Valid.ne (hd : Valid (some d)) : d ≠ 0 := ne_of_gt (lt_of_lt_of_le (by decide) hd.two)
lemma Valid.cast_ne (hd : Valid (some d)) : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne
lemma Valid.two_le (hd : Valid (some d)) : (2:ℝ) ≤ d := by exact_mod_cast hd.two
lemma Valid.one_lt (hd : Valid (some d)) : (1:ℝ) < d := one_lt_two.trans_le hd.two_le

lemma norm_intCast (z : ℤ) : ‖(z:K)‖ = ‖z‖ := by
  rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]
  rfl

namespace Grid

lemma zero : Grid d a (0 : K) := ⟨0,by simp⟩
lemma zpow : Grid d a ((d:K)^a) := ⟨1,by simp⟩

lemma cast (z : ℤ) : Grid d 0 (z : K) := ⟨z,by simp⟩

lemma one : Grid d 0 (1 : K) := ⟨1,by simp⟩

lemma neg (hx : Grid d a x) : Grid d a (-x) :=
  let ⟨z,h⟩ := hx; ⟨-z,by rw [h,Int.cast_neg,mul_neg]⟩

lemma add (hx : Grid d a x) (hy : Grid d a y) : Grid d a (x+y) :=
  let ⟨z,h⟩ := hx
  let ⟨w,g⟩ := hy
  ⟨z+w, by rw [h,g,Int.cast_add,mul_add]⟩

lemma sub (hx : Grid d a x) (hy : Grid d a y) : Grid d a (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma sum {s : Finset I} {f : I → K} (hf : ∀ i ∈ s, Grid d a (f i)) :
    Grid d a (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => Grid.add) zero hf

lemma mul (hx : Grid d a x) (hy : Grid d b y) (hd : Valid (some d)) :
    Grid d (a+b) (x*y) :=
  let ⟨z,h⟩ := hx
  let ⟨w,g⟩ := hy
  ⟨z*w, by rw [h,g,Int.cast_mul,zpow_add₀ hd.cast_ne]; ring⟩

lemma scale (hx : Grid d a x) (z : ℤ) : Grid d a (z*x) :=
  let ⟨w,g⟩ := hx
  ⟨z*w, by rw [g,Int.cast_mul]; ring⟩

lemma prod (hd : Valid (some d)) {s : Finset I} {f : I → K} {e : I → ℤ}
    (hf : ∀ i ∈ s, Grid d (e i) (f i)) :
    Grid d (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.prod_empty] using (one (K := K) (d := d))
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    exact hf.1.mul (ih hf.2) hd

lemma weaken (hx : Grid d a x) (hd : Valid (some d)) (h : b ≤ a) : Grid d b x := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨(d:ℤ)^(a-b).toNat * z, ?_⟩
  rw [Int.cast_mul, Int.cast_pow,Int.cast_natCast,← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr h), ←mul_assoc, ← zpow_add₀ hd.cast_ne,
    add_sub_cancel]

lemma norm (hx : Grid d a x) (h : x ≠ 0) : (d:ℝ)^a ≤ ‖x‖ := by
  obtain ⟨z,rfl⟩ := hx
  have hz : z ≠ 0 := Int.cast_ne_zero.mp (right_ne_zero_of_mul h)
  rw [norm_mul,norm_zpow, RCLike.norm_natCast,norm_intCast]
  refine le_mul_of_one_le_right (by positivity) ?_
  change 1 ≤ |(z:ℝ)|
  exact_mod_cast Int.one_le_abs hz

end Grid

/-! ## Noise -/

lemma Noise.zero : Noise m q h (0 : K) := by
  have g : ‖(0:K)‖ ≤ ((2:ℝ)^q)⁻¹ := by rw [norm_zero]; positivity
  cases m with
  | none => exact g
  | some d => exact ⟨0,g,Grid.zero,by rw [sub_zero]; exact Grid.zero⟩

lemma Noise.small (hx : ‖x‖ ≤ ((2:ℝ)^q)⁻¹) (g : Grid d (-(h:ℤ)) x) :
    Noise (some d) q h x :=
  ⟨x,hx,g, by rw [sub_self]; exact Grid.zero⟩

lemma Noise.divisible (hx : Grid d q x) : Noise (some d) q h x :=
  ⟨0, by rw [norm_zero]; positivity, Grid.zero,by simpa⟩

lemma Noise.grid (hx : Noise (some d) q h x) (hd : Valid (some d)) :
    Grid d (-(h:ℤ)) x := by
  obtain ⟨e,_,h,g⟩ := hx
  exact sub_add_cancel x e ▸ (g.weaken hd (by omega)).add h

lemma Noise.weaken (hx : Noise m q h x) (hm : Valid m) {q' h'} (hq : q' ≤ q) (hh : h ≤ h') :
    Noise m q' h' x := by
  have l : ((2:ℝ)^q)⁻¹ ≤ ((2:ℝ)^q')⁻¹ :=
    by gcongr; norm_num
  cases m with
  | none => exact le_trans hx l
  | some d =>
    obtain ⟨e,he,g,k⟩ := hx
    exact ⟨e,he.trans l,g.weaken hm (by omega),k.weaken hm (by omega)⟩

lemma Noise.neg (hx : Noise m q h x) : Noise m q h (-x) := by
  cases m with
  | none => simpa [Noise]
  | some d =>
    obtain ⟨e,he,g,k⟩ := hx
    exact ⟨-e,by simpa,g.neg,by simpa [sub_eq_add_neg, add_comm] using k.neg⟩

lemma Near.weaken {t t' : X → K} (ht : Near m q h t t')
    (hm : Valid m) {q' h'} (hq : q' ≤ q) (hh : h ≤ h') :
    Near m q' h' t t' :=
  fun i => (ht i).weaken hm hq hh

lemma Near.symm {t t' : X → K} (ht : Near m q h t t') : Near m q h t' t :=
  fun i => by simpa using (ht i).neg

lemma Noise.linear [Fintype I] (hm : Valid m) {v : I → ℤ} {c : ℕ}
    (hv : ∑ i, ‖v i‖ ≤ 2^c) {x : I → K} (hx : ∀ i, Noise m (q+c) h (x i)) :
    Noise m q h (∑ i, v i * x i) := by
  have est {e : I → K} (he : ∀ i, ‖e i‖ ≤ ((2:ℝ)^(q+c))⁻¹) :
      ‖∑ i, v i * e i‖ ≤ ((2:ℝ)^q)⁻¹ := by
    calc
      _ ≤ ∑ i, ‖v i‖ * ((2:ℝ)^(q+c))⁻¹ := by
        refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul,norm_intCast]
        exact mul_le_mul_of_nonneg_left (he i) (norm_nonneg _)
      _ ≤ 2^c * ((2:ℝ)^(q+c))⁻¹ := by rw [←Finset.sum_mul]; gcongr
      _ = _ := by rw [pow_add]; field_simp
  cases m with
  | none => exact est hx
  | some d =>
    simp only [Noise] at hx
    choose e he g k using hx
    refine ⟨_,est he,Grid.sum (fun i _ => (g i).scale _),?_⟩
    rw [←Finset.sum_sub_distrib]
    simp_rw [←mul_sub]
    exact Grid.sum fun i _ => ((k i).scale _).weaken hm (by omega)

lemma near_mix {Y Ω : Type} [Fintype X] [Fintype Ω]
    (m : Mode) (hm : Valid m)
    (f : Y → Ω → X → ℤ) (cost : ℕ) (hc : ∀ y, mass (f y) ≤ 2^cost)
    (x x' : Ω → X → K) (q h : ℕ)
    (hx : ∀ e, Near m (q+cost) h (x e) (x' e)) :
    Near m q h (mix f x) (mix f x') := by
  intro y
  simp only [mix, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib, ←mul_sub]
  rw [← Fintype.sum_prod_type']
  exact Noise.linear hm (c := cost)
    (by simpa [Fintype.sum_prod_type,mass,finsum_eq_sum_of_fintype] using hc y)
    (fun i => hx _ _)

/-! ## Units -/

theorem UnitsLaw.of_prerequisites : UnitsLaw where
  forward K _ d hd q h r hqr x e he hs hl := by
    refine ⟨e,he.trans ?_,hs,hl.weaken hd ?_⟩
    · rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]
      apply inv_anti₀ (by positivity)
      exact (Real.rpow_le_rpow (by norm_num) hd.two_le (Nat.cast_nonneg q)).trans
        (Real.rpow_le_rpow_of_exponent_le hd.one_lt.le hqr)
    · exact_mod_cast hqr.trans (Nat.le_ceil r)
  back K _ d hd q h x hx := by
    obtain ⟨e,he,hs,hl⟩ := hx
    refine ⟨e,he.trans ?_,hs,hl.weaken hd ?_⟩
    · have hd0 := hd.one_lt
      rw [pow_mul]
      gcongr
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    · have hd2 := hd.two
      exact_mod_cast Nat.le_mul_of_pos_left q (show 0 < d by omega)

/-! ## OAI.NumberTheory.Transcendence.TensorRate L1365 -/

section
variable {n : ℕ} (hd : Valid (some d))

lemma ramp_eq (i j : Fin (2^n)) :
    ramp K d n (i,j) = (d:K)^((n^2:ℕ) * ((i.val:ℤ)-j.val)) := by
  rw [zpow_mul,zpow_natCast]
  rfl

include hd

lemma below {i j : Fin (2^n)} (h : j < i) :
    Grid d (↑(n^2 : ℕ)) (ramp K d n (i,j)) := by
  rw [ramp_eq]
  apply Grid.zpow.weaken hd
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by omega)

lemma above {i j : Fin (2^n)} (h : i < j) :
    ‖ramp K d n (i,j)‖ ≤ ((d : ℝ)^(n^2))⁻¹ ∧ Grid d (-(depth n : ℤ)) (ramp K d n (i,j)) := by
  rw [ramp_eq, norm_zpow, RCLike.norm_natCast]
  constructor
  · rw [← zpow_natCast, ← zpow_neg]
    refine zpow_right_mono₀ hd.one_lt.le ?_
    exact (mul_le_mul_of_nonneg_left (show ((i.val:ℤ)-j.val) ≤ -1 by omega)
      (Nat.cast_nonneg (n^2))).trans_eq (mul_neg_one _)
  · apply Grid.zpow.weaken hd
    rw [depth,Nat.cast_mul, ←mul_neg]
    exact mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg _)

lemma ramp_rank : ∃ f g : Fin (2^n) → K, ramp K d n = tmul f g := by
  let z := (d:K)^(n^2)
  refine ⟨fun i => z^(i.val:ℤ), fun j => z^(-(j.val:ℤ)), ?_⟩
  funext p
  exact zpow_add₀ (pow_ne_zero _ hd.cast_ne) _ _

lemma least_ramp : IsLeast
    {h | Near (some d) (n^2) h (wire (Fin (2^n)) K) (ramp K d n)} (depth n) := by
  constructor
  · rintro ⟨i,j⟩
    rcases lt_trichotomy i j with hij|rfl|hji
    · rw [wire,ite_eq_right hij.ne,zero_sub]
      obtain ⟨le,g⟩ := above (K := K) hd hij
      apply Noise.neg
      apply Noise.small _ g
      exact le.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hd.two_le _))
    · rw [wire,ite_eq_left rfl,ramp]
      simpa using (Noise.zero (m := some d) (q := n^2) (h := depth n) (K := K))
    · rw [wire,ite_eq_right hji.ne',zero_sub]
      exact Noise.neg (Noise.divisible (below hd hji))
  · intro h hh
    have hn : 0 < 2^n := by positivity
    let i : Fin (2^n) := ⟨0,hn⟩
    let j : Fin (2^n) := ⟨2^n-1,by omega⟩
    have g : Grid d (-(h:ℤ)) (ramp K d n (i,j)) := by
      rw [← sub_sub_self (wire _ K (i,j)) (ramp K d n (i,j))]
      refine Grid.sub ?_ ((hh _).grid hd)
      unfold wire
      split
      · exact Grid.one.weaken hd (by omega)
      · exact Grid.zero
    have e : ((n^2:ℕ) : ℤ) * ((i.val:ℤ)-j.val) = -(depth n : ℤ) := by
      simp [i,j,depth]
      ring
    rw [ramp_eq,e] at g
    have le := g.norm (zpow_ne_zero _ hd.cast_ne)
    rw [norm_zpow,RCLike.norm_natCast] at le
    have := (zpow_right_strictMono₀ hd.one_lt).le_iff_le.mp le
    omega

end

lemma logb_div : Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) := by
  simp_rw [Real.logb, div_right_comm _ (Real.log 2)]
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2)
  rwa [zero_div] at h

lemma precisionCost_depth (d : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ precisionCost (some d) (depth n) / n ∧
    precisionCost (some d) (depth n) / n ≤ 1 + 2 * (Real.logb 2 n / n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have h : (2:ℝ) ≤ (n:ℝ)^2 := by nlinarith
  have g : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have e : (depth n : ℝ) = (n:ℝ)^2 * (2^n-1) := by
    rw [depth, Nat.cast_mul, Nat.cast_sub (by exact_mod_cast g)]
    push_cast
    rfl
  rw [precisionCost, le_div_iff₀ pos, div_le_iff₀ pos, add_mul, mul_assoc, div_mul_cancel₀ _ pos.ne',
    one_mul]
  have k : Real.logb 2 (2^n) = n := by rw [Real.logb_pow]; norm_num
  constructor
  · apply k.symm.trans_le
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    rw [e]
    linarith only [mul_nonneg (show 0 ≤ (n:ℝ)^2-1 by linarith) (sub_nonneg.mpr g)]
  · have u : (2:ℝ) + depth n ≤ 2^n * (n:ℝ)^2 := by rw [e]; linarith only [h]
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) u).trans_eq ?_
    rw [Real.logb_mul (by positivity) (by positivity), k, Real.logb_pow]
    norm_num

theorem Example.of_prerequisites : Example where
  matrix K _ d hd n := by
    refine ⟨fun i => by simp [ramp], fun _ _ => below hd, fun _ _ => above hd,
      ramp_rank hd, ?_, least_ramp hd⟩
    intro S p a b
    obtain ⟨f,g,e⟩ := ramp_rank (K := K) (n := n) hd
    rw [e]
    apply le_antisymm _ (p.nonneg _)
    apply le_trans _ p.one.le
    exact p.res (Obj.Res.pure one_ne_zero <|
      (Layout.at_atom a f).pure.tmul (Layout.at_atom b g).pure)
  asymptotic d := by
    have u := tendsto_const_nhds (x := (1:ℝ)) |>.add (logb_div.const_mul 2)
    rw [mul_zero,add_zero] at u
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
      ((eventually_ge_atTop 2).mono fun _ h => (precisionCost_depth d h).1)
      ((eventually_ge_atTop 2).mono fun _ h => (precisionCost_depth d h).2)

end OAI.NumberTheory.Transcendence.TensorRate.Copy
