module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFPID

/-!
# Cyclic gluing equations
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.Construction

open Arith.Local Deep
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]
local notation "T" => Tilt p O
local notation "B" => Ainf p O
local notation "F" => Flat p
local notation "K" => unram p
local notation "W" => integers K
local notation "D" => Raw p


open IsUltrametricDist

private lemma solveOn {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [IsUltrametricDist X] [CompleteSpace X] (f : X →+ Y) (hf : Continuous f)
    (a : Y) {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < 1)
    (step : ∀ c : Y, ‖c‖ ≤ ‖a‖ → ∃ x, ‖x‖ ≤ ‖c‖ ∧ ‖c - f x‖ ≤ δ*‖c‖) :
    ∃ x, ‖x‖ ≤ ‖a‖ ∧ f x = a := by
  let r (n : ℕ) := δ^n * ‖a‖
  have hr : Antitone r := fun _ _ h => mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hd hd'.le h) (norm_nonneg _)
  have ht : Tendsto r atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd').mul_const ‖a‖
  have bound n : r n ≤ ‖a‖ := by simpa [r] using hr (Nat.zero_le n)
  refine (fun ⟨_,x,hx,hu,_⟩ => ?_) (refinePoints hr ht
    (fun n x => ‖x‖ ≤ ‖a‖ ∧ ‖a - f x‖ ≤ r n) ⟨0,by simp [r]⟩ ?_)
  · rintro n x ⟨hx,e⟩
    obtain ⟨y,hy,ey⟩ := step _ (e.trans (bound n))
    refine ⟨x+y,⟨(norm_add_le_max ..).trans (max_le hx (hy.trans (e.trans (bound n)))),?_⟩,?_⟩
    · rw [map_add, ← sub_sub, show r (n+1) = δ*r n by unfold r; rw [pow_succ', mul_assoc]]
      exact ey.trans (mul_le_mul_of_nonneg_left e hd)
    · simpa [dist_comm x (x+y)] using hy.trans e
  · refine ⟨x, le_of_tendsto' hx.norm (fun n => (hu n).1), ?_⟩
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub ((hf.tendsto x).comp hx)).norm ht (fun n => (hu n).2)))).symm

variable {h : ℕ} [NeZero h]
local notation "I" => ZMod h

private def run {X : Type*} (f : I → X → X) (x : X) (n : ℕ) : X :=
  Nat.rec x (fun i => f i) n

omit [NeZero h] in
private lemma run_succ {X : Type*} (f : I → X → X) (x : X) (n : ℕ) :
    run f x (n+1) = f n (run f x n) := rfl

private lemma recurrent {X : Type*} (f : I → X → X) (x : X) (e : run f x h = x) :
    ∃ z : I → X, z 0 = x ∧ ∀ i, z (i+1) = f i (z i) := by
  refine ⟨fun i => run f x i.val, by dsimp only; rw [ZMod.val_zero]; rfl, fun i => ?_⟩
  dsimp only
  rw [← show ((i.val+1 : ℕ) : I) = i+1 by simp, ZMod.val_natCast]
  conv => rhs; rw [show f i = f i.val by simp, ← run_succ f]
  rcases (show i.val+1 ≤ h from i.val_lt).lt_or_eq with h'|h'
  · rw [Nat.mod_eq_of_lt h']
  · rw [h',Nat.mod_self,e]; rfl

private lemma recInt (a : I → ℤ) (ha : ∑ i, a i = 0) :
    ∃ z : I → ℤ, ∀ i, z i = a i + z (i+1) := by
  let f (i) (x) := x - a i
  have e (n) : run f 0 n = -∑ i ∈ Finset.range n, a i := by
    induction n with
    | zero => simp; rfl
    | succ n ih =>
      rw [run_succ, ih, Finset.sum_range_succ]
      unfold f; ring
  have g : ∑ i ∈ Finset.range h, a i = ∑ i, a i :=
    Finset.sum_bij' (fun i _ => i) (fun i _ => i.val) (fun _ _ => Finset.mem_univ _)
      (fun i _ => Finset.mem_range.mpr i.val_lt)
      (fun _ hi => ZMod.val_natCast_of_lt (Finset.mem_range.mp hi))
      (by simp) (fun _ _ => rfl)
  obtain ⟨z,_,hz⟩ := recurrent f 0 (by rw [e,g,ha,neg_zero])
  exact ⟨z, fun i => by rw [hz]; unfold f; ring⟩

private lemma recMul (a : I → F) (ha : ∀ i, a i ≠ 0) :
    ∃ z : I → F, (∀ i, z i ≠ 0) ∧ ∀ i, z i ^ p = a i * z (i+1) := by
  let f (i) (x) := x^p / a i
  have e (x) (n) : run f x n = x^(p^n) * run f 1 n := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run_succ, run_succ, ih, pow_succ p, pow_mul]
      unfold f
      rw [mul_pow,mul_div_assoc]
  have ne (n) : run f 1 n ≠ 0 := by
    induction n with
    | zero => exact one_ne_zero
    | succ n ih => exact div_ne_zero (pow_ne_zero _ ih) (ha _)
  have hp : 1 < p^h := one_lt_pow₀ (primeFacts p).1.one_lt (NeZero.ne h)
  have hp' := Nat.sub_pos_of_lt hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (run f 1 h)⁻¹ hp'
  have nx : x ≠ 0 := fun he => inv_ne_zero (ne h) (by rw [← hx,he,zero_pow hp'.ne'])
  obtain ⟨z,z0,hz⟩ := recurrent f x (by
    rw [e,← Nat.sub_add_cancel hp.le, pow_succ',hx,mul_assoc,inv_mul_cancel₀ (ne h),mul_one])
  have nz (n : ℕ) : z n ≠ 0 := by
    induction n with
    | zero => rwa [Nat.cast_zero,z0]
    | succ n ih =>
      rw [Nat.cast_succ,hz]
      exact div_ne_zero (pow_ne_zero _ ih) (ha _)
  exact ⟨z,fun i => by simpa using nz i.val, fun i => by rw [hz]; exact (mul_div_cancel₀ _ (ha i)).symm⟩

open Polynomial in
private lemma recAdd (a : I → F) :
    ∃ z : I → F, ∀ i, z i ^ p - z (i+1) = a i := by
  let f (i) (x) := x^p - a i
  have e (x) (n) : run f x n = x^(p^n) + run f 0 n := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      rw [run_succ, run_succ, ih, pow_succ p, pow_mul]
      unfold f
      rw [add_pow_char,add_sub_assoc]
  have hp : 1 < p^h := one_lt_pow₀ (primeFacts p).1.one_lt (NeZero.ne h)
  have hp' : (1 : WithBot ℕ) < ↑(p^h) := by exact_mod_cast hp
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (X^(p^h) - X + C (run f 0 h)) (by
    have d : (X^(p^h) - X : F[X]).degree = ↑(p^h) := by
      rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
      rwa [degree_X,degree_X_pow]
    rw [degree_add_eq_left_of_degree_lt,d]
    · exact (zero_lt_one.trans hp').ne'
    · rw [d]; exact degree_C_le.trans_lt (zero_lt_one.trans hp'))
  simp only [IsRoot, eval_add, eval_sub, eval_pow, eval_X, eval_C] at hx
  obtain ⟨z,_,hz⟩ := recurrent f x (by rw [e]; linear_combination hx)
  exact ⟨z, fun i => by rw [hz]; unfold f; ring⟩

local instance {X : Type*} [MetricSpace X] [IsUltrametricDist X] :
    IsUltrametricDist (I → X) := ⟨fun x y z => (dist_pi_le_iff (by positivity)).mpr fun i =>
  (IsUltrametricDist.dist_triangle_max ..).trans (max_le_max (dist_le_pi_dist x y i)
    (dist_le_pi_dist y z i))⟩

private lemma attain {X : Type*} [NormedAddCommGroup X] (a : I → X) :
    ∃ i, ‖a i‖ = ‖a‖ := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => ‖a i‖) Finset.univ_nonempty
  exact ⟨i,(norm_le_pi_norm a i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ _)))⟩

private lemma artin (a : I → F) :
    ∃ z : I → F, ‖z‖ ≤ ‖a‖ ∧ ∀ i, z i ^ p - z (i+1) = a i := by
  have hp := (primeFacts p).1.one_lt
  rcases le_or_gt 1 ‖a‖ with ha|ha
  · obtain ⟨z,hz⟩ := recAdd a
    refine ⟨z, ?_,hz⟩
    by_contra! h
    obtain ⟨i,hi⟩ := attain z
    have := norm_add_le_max (a i) (z (i+1)) |>.trans (max_le ((norm_le_pi_norm a i).trans h.le)
      (norm_le_pi_norm z _))
    rw [← hz i, sub_add_cancel,norm_pow,hi] at this
    exact (lt_self_pow₀ (ha.trans_lt h) hp).not_ge this
  let f : (I → F) →+ (I → F) := {
    toFun := fun z i => z i ^ p - z (i+1)
    map_zero' := by ext; simp [zero_pow (by omega : p ≠ 0)]
    map_add' := fun _ _ => by ext; simp only [Pi.add_apply, add_pow_char]; ring
  }
  refine (fun ⟨z,hz,e⟩ => ⟨z,hz,congrFun e⟩)
    (solveOn f (continuous_pi (fun i => ((continuous_apply i).pow p).sub (continuous_apply (i+1))))
      a (norm_nonneg _) ha ?_)
  intro c hc
  refine ⟨fun i => -c (i-1), (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => by simpa using norm_le_pi_norm c (i-1)), (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun i => ?_)⟩
  change ‖c i - ((-c (i-1))^p - -c (i+1-1))‖ ≤ _
  rw [add_sub_cancel_right, sub_neg_eq_add, sub_add_eq_sub_sub_swap,sub_self,zero_sub,
    norm_neg,norm_pow,norm_neg]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c _) p).trans
    ((pow_le_pow_of_le_one (norm_nonneg _) (hc.trans ha.le) (show 2 ≤ p from hp)).trans
      (by rw [sq]; gcongr))

namespace Frame

variable (M : Frame p)

@[expose] def diff (b : I → M.L) : (I → M.A) →+ (I → M.L) where
  toFun x i := M.hi (x i) - b i * M.lo (x (i+1))
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp only [Pi.add_apply,map_add]; ring

omit [NeZero h] in
lemma diff_apply (b : I → M.L) (x) (i) :
    M.diff b x i = M.hi (x i) - b i * M.lo (x (i+1)) := rfl

omit [NeZero h] in
lemma continuous_diff (b : I → M.L) : Continuous (M.diff b) :=
  continuous_pi fun i => (M.continuous_hi.comp (continuous_apply i)).sub
    (continuous_const.mul (M.continuous_lo.comp (continuous_apply (i+1))))

private lemma carry_bound (k) (a b : F) {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖M.lo (M.mon k a) + M.lo (M.mon k b) - M.lo (M.mon k (a+b))‖ ≤
        (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ ^ k * r ^ M.R.r) := by
  obtain ⟨c,x,hc,e⟩ := M.carry a b
  rw [lo_mon,lo_mon,lo_mon, ← mul_add, ← mul_sub, ← map_add, ← map_sub, e, map_mul,norm_mul,norm_mul,
    norm_zpow,norm_p,norm_lo_mon,zpow_one, mul_left_comm (p : ℝ)⁻¹ ((p : ℝ)⁻¹ ^ k)]
  refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (by positivity)
      ((M.norm_lo_le _).trans (M.norm_of_le _))).trans ?_) (by positivity)
  gcongr
  · exact M.R.pos.le
  · rw [hc]; exact max_le ha hb

private def rhs (k) (a : I → F) (i : I) := M.lo (M.mon k (a i))

private lemma solve_rhs (k) (a : I → F) {C : ℝ} (ha : ∀ i, ‖M.rhs k a i‖ ≤ C) :
    ∃ x : I → M.A, ‖x‖ ≤ C ∧ ‖M.rhs k a - M.diff 1 x‖ ≤ (p : ℝ)⁻¹ * C := by
  have hn := (norm_nonneg _).trans (ha 0)
  obtain ⟨j,hj⟩ := attain a
  have hC := ha j
  rw [rhs,norm_lo_mon,hj] at hC
  have hb (b : F) (h : ‖b‖ ≤ ‖a‖) : ‖M.lo (M.mon k b)‖ ≤ C := by
    rw [norm_lo_mon]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h M.R.pos.le)
      (by positivity)).trans hC
  obtain ⟨z,hz,e⟩ := artin a
  have hz' i := (norm_le_pi_norm z i).trans hz
  refine ⟨fun i => M.mon k (z i), (pi_norm_le_iff_of_nonneg hn).mpr (fun i => ?_),
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => ?_)⟩
  · rw [norm_A,hi_mon,sub_eq_iff_eq_add.mp (e i)]
    exact max_le (hb _ (hz' _)) (hb _ ((norm_add_le_max ..).trans
      (max_le (norm_le_pi_norm a i) (hz' _))))
  · rw [Pi.sub_apply,diff_apply,rhs,hi_mon,sub_eq_iff_eq_add.mp (e i),Pi.one_apply,one_mul]
    rw [sub_sub_eq_add_sub]
    exact (M.carry_bound k _ _ (norm_le_pi_norm a i) (hz' (i+1))).trans
      (mul_le_mul_of_nonneg_left hC (by positivity))

private lemma common_poly (y : I → M.L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, ∃ a : I → ℤ → F, ∀ i, ‖y i - M.lo (M.poly s (a i))‖ ≤ ε := by
  choose s a e using (fun i => M.approx_lo (y i) hε)
  refine ⟨Finset.univ.biUnion s, fun i k => if k ∈ s i then a i k else 0, fun i => ?_⟩
  have hp : M.poly (Finset.univ.biUnion s) (fun k => if k ∈ s i then a i k else 0) =
      M.poly (s i) (a i) := by
    rw [poly,← Finset.sum_subset (s₁:=s i)]
    · exact Finset.sum_congr rfl (fun k hk => by simp [hk])
    · exact fun k hk => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩
    · intro k _ h; simp [h,mon_zero]
  rw [hp]
  exact (e i).le

lemma solve_one (a : I → M.L) : ∃ x, ‖x‖ ≤ ‖a‖ ∧ M.diff 1 x = a := by
  have hp := (primeFacts p).2
  have hp' := inv_pos.mpr hp.2.1
  refine solveOn _ (M.continuous_diff _) a hp'.le hp.2.2 (fun c _ => ?_)
  by_cases hc : c = 0
  · exact ⟨0,by simp [hc]⟩
  obtain ⟨s,v,e⟩ := M.common_poly c (mul_pos hp' (norm_pos_iff.mpr hc))
  have hb k (hk : k ∈ s) i : ‖M.rhs k (fun j => v j k) i‖ ≤ ‖c‖ :=
    (M.low.term_le (v i) hk).trans (bound_move ((e i).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp.2.2.le)) (norm_le_pi_norm c i))
  choose! x hx he using (fun k hk => M.solve_rhs k _ (hb k hk))
  refine ⟨∑ k ∈ s, x k, norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) hx,
    tri (y:=∑ k ∈ s, M.rhs k (fun j => v j k)) ?_ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simpa only [Pi.sub_apply,Finset.sum_apply,rhs,poly,map_sum] using e i
  · rw [map_sum, ← Finset.sum_sub_distrib]
    exact norm_sum_le_of_forall_le_of_nonneg (by positivity) he

lemma solve_small (b : I → M.L) (hb : ‖b - 1‖ < 1) (a : I → M.L) :
    ∃ x, ‖x‖ ≤ ‖a‖ ∧ M.diff b x = a := by
  refine solveOn _ (M.continuous_diff _) a (norm_nonneg _) hb (fun c _ => ?_)
  obtain ⟨x,hx,rfl⟩ := M.solve_one c
  refine ⟨x,hx,(pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_⟩
  rw [Pi.sub_apply,diff_apply,diff_apply,sub_sub_sub_cancel_left,← sub_mul,norm_mul]
  exact mul_le_mul (norm_le_pi_norm (b-1) i)
    ((M.norm_lo_le _).trans ((norm_le_pi_norm x _).trans hx))
    (norm_nonneg _) (norm_nonneg _)

private lemma unit_small (b : I → M.L) (hb : ‖b - 1‖ < 1) :
    ∃ x : I → M.A, (∀ i, IsUnit (x i)) ∧ ∀ i, M.hi (x i) = b i * M.lo (x (i+1)) := by
  obtain ⟨x,hx,e⟩ := M.solve_small b hb (b-1)
  refine ⟨fun i => 1 + x i, fun i => ?_, fun i => ?_⟩
  · dsimp only; rw [← sub_neg_eq_add]; apply isUnit_one_sub_of_norm_lt_one
    rw [norm_neg]; exact ((norm_le_pi_norm x i).trans_lt (hx.trans_lt hb))
  · have g := congrFun e i
    rw [diff_apply,Pi.sub_apply,Pi.one_apply] at g
    dsimp only; rw [map_add,map_add,map_one,map_one]
    linear_combination g

lemma solve_unit (b : I → M.L) (hb : ∀ i, b i ≠ 0) (hs : ∑ i, M.pivot (b i) = 0) :
    ∃ x : I → M.A, (∀ i, IsUnit (x i)) ∧ ∀ i, M.hi (x i) = b i * M.lo (x (i+1)) := by
  choose a ha e using (fun i => M.leading _ (hb i))
  let c i := M.lo (M.mon (M.pivot (b i)) (a i))
  obtain ⟨k,hk⟩ := recInt _ hs
  obtain ⟨z,nz,hz⟩ := recMul a ha
  let y i := M.mon (k i) (z i)
  have ey i : M.hi (y i) = c i * M.lo (y (i+1)) := by
    unfold y c
    rw [hi_mon,hz,hk i, ← mon_mul,map_mul]
  have nc i : c i ≠ 0 := (e i).symm.ne
  have he : ‖(b/c) - 1‖ < 1 := by
    refine (pi_norm_lt_iff zero_lt_one).mpr (fun i => ?_)
    rw [Pi.sub_apply,Pi.one_apply,Pi.div_apply,norm_sub_rev, ← M.close_mul_iff (nc i),
      mul_div_cancel₀ _ (nc i)]
    exact (e i).symm
  obtain ⟨x,hx,ex⟩ := M.unit_small _ he
  refine ⟨fun i => x i * y i,fun i => (hx i).mul (M.mon_unit _ (nz i)),fun i => ?_⟩
  dsimp only; rw [map_mul,map_mul,ey,ex,Pi.div_apply,mul_mul_mul_comm,div_mul_cancel₀ _ (nc i)]

lemma width_one : M.width 1 = 0 := M.width_unit isUnit_one

lemma width_pow {t} (ht : t ≠ 0) (n : ℕ) : M.width (t^n) = n * M.width t := by
  induction n with
  | zero => simp [width_one]
  | succ n ih => rw [pow_succ,M.width_mul (pow_ne_zero n ht) ht,ih,Nat.cast_succ,add_mul,one_mul]

lemma solve_nonzero {t : M.A} (ht : t ≠ 0) (hw : M.width t = 1) (b : I → M.L)
    (hb : ∀ i, b i ≠ 0) (hs : 0 ≤ ∑ i, M.pivot (b i)) :
    ∃ x : I → M.A, (∀ i, x i ≠ 0) ∧ ∀ i, M.hi (x i) = b i * M.lo (x (i+1)) := by
  let n := (∑ i, M.pivot (b i)).toNat
  let y (i : I) := if i = 0 then t^n else 1
  have ny i : y i ≠ 0 := by unfold y; split; exact pow_ne_zero _ ht; exact one_ne_zero
  have hy i : M.width (y i) = if i = 0 then ∑ i, M.pivot (b i) else 0 := by
    unfold y; split
    · rw [M.width_pow ht,hw,mul_one,Int.toNat_of_nonneg hs]
    · exact M.width_one
  let c i := b i * M.lo (y (i+1)) / M.hi (y i)
  have hc : ∑ i, M.pivot (c i) = 0 := by
    have e i : M.pivot (c i) = M.pivot (b i) +
        M.pivot (M.lo (y (i+1))) - M.pivot (M.lo (y i)) - M.width (y i) := by
      rw [width,M.pivot_div (mul_ne_zero (hb i) (M.lo_ne (ny _))) (M.hi_ne (ny _)),
        M.pivot_mul (hb i) (M.lo_ne (ny _))]
      ring
    have s : ∑ i, M.pivot (M.lo (y (i+1))) = ∑ i, M.pivot (M.lo (y i)) :=
      Equiv.sum_comp (Equiv.addRight (1 : I)) (fun i => M.pivot (M.lo (y i)))
    simp only [e,hy,Finset.sum_sub_distrib,Finset.sum_add_distrib,s]
    simp
  obtain ⟨x,hx,e⟩ := M.solve_unit c
    (fun i => div_ne_zero (mul_ne_zero (hb i) (M.lo_ne (ny _))) (M.hi_ne (ny _))) hc
  refine ⟨y*x,fun i => mul_ne_zero (ny i) (hx i).ne_zero, fun i => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,e,← mul_assoc,mul_div_cancel₀ _ (M.hi_ne (ny i)),
    mul_assoc]

lemma solve_add_of_width {t : M.A} (ht : t ≠ 0) (hw : M.width t = 1) (b : I → M.L)
    (hb : ∀ i, b i ≠ 0) (hs : 0 ≤ ∑ i, M.pivot (b i)) (c : I → M.L) :
    ∃ x : I → M.A, ∀ i, M.hi (x i) - b i * M.lo (x (i+1)) = c i := by
  obtain ⟨y,ny,e⟩ := M.solve_nonzero ht hw b hb hs
  obtain ⟨x,_,ex⟩ := M.solve_one (fun i => c i / M.hi (y i))
  refine ⟨y*x, fun i => ?_⟩
  have g := congrFun ex i
  rw [diff_apply,Pi.one_apply,one_mul] at g
  rw [Pi.mul_apply,Pi.mul_apply,map_mul,map_mul,← mul_assoc, ← e, ← mul_sub,g,
    mul_div_cancel₀ _ (M.hi_ne (ny i))]

end Frame
end OAI.NumberTheory.Transcendence.FF.Construction
