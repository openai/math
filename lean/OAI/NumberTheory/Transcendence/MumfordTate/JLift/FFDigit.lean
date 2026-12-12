module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFTilt

/-!
# Digit absolute values on A-inf at irrational radius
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

/-! ### Numerical characterization of pivot -/

structure Radius where
  r : ℝ
  pos : 0 < r
  irr : Irrational r

namespace Radius

variable (R : Radius)

variable (p) in
@[expose] def Has (x : ℝ) (k : ℤ) : Prop := ∃ q : ℚ, x = (p : ℝ) ^ (-(k : ℝ) + q*R.r)

lemma sep (a b q : ℚ) (h : (a : ℝ) - b = (q : ℝ)*R.r) : a = b := by
  by_cases hq : (q : ℝ) = 0
  · rw [hq,zero_mul,sub_eq_zero] at h; exact_mod_cast h
  exfalso
  apply R.irr.ne_rat ((a-b)/q)
  push_cast
  rw [h, mul_div_cancel_left₀ _ hq]

variable {R} {x y : ℝ} {i j : ℤ}

lemma Has.unique (hi : R.Has p x i) (hj : R.Has p x j) : i = j := by
  obtain ⟨a,rfl⟩ := hi
  obtain ⟨b,h⟩ := hj
  have hp := (primeFacts p).2
  rw [Real.rpow_right_inj hp.2.1 hp.1.ne'] at h
  exact_mod_cast R.sep i j (a-b) (by push_cast; linarith)

lemma Has.rat (hi : R.Has p x i) {q : ℚ} (h : x = (p : ℝ) ^ (q : ℝ)) : q = -(i : ℚ) := by
  obtain ⟨a,rfl⟩ := hi
  have hp := (primeFacts p).2
  rw [Real.rpow_right_inj hp.2.1 hp.1.ne'] at h
  exact R.sep _ _ a (by push_cast; linarith)

lemma Has.mul (hi : R.Has p x i) (hj : R.Has p y j) : R.Has p (x*y) (i+j) := by
  obtain ⟨a,rfl⟩ := hi
  obtain ⟨b,rfl⟩ := hj
  refine ⟨a+b,?_⟩
  push_cast
  rw [← Real.rpow_add (primeFacts p).2.2.1]
  ring_nf

variable (R)

variable (p) in
omit [Fact p.Prime] in
lemma has_p_zpow (k : ℤ) : R.Has p ((p : ℝ)⁻¹ ^ k) k :=
  ⟨0, by rw [Rat.cast_zero,zero_mul,add_zero,Real.rpow_neg (by positivity),Real.rpow_intCast,inv_zpow]⟩

lemma has_teich {x : F} (hx : x ≠ 0) : R.Has p (‖x‖ ^ R.r) 0 := by
  obtain ⟨q,hq⟩ := Flat.norm_rat hx
  exact ⟨q, by rw [hq,Int.cast_zero,neg_zero,zero_add,Real.rpow_mul (by positivity)]⟩

end Radius

/-! ### Digits -/

open Ainf (red teich)

private lemma exists_tail (x : B) : ∃ y, x = teich (red x) + p * y := by
  obtain ⟨y,hy⟩ := Ainf.red_eq.mp (Ainf.red_teich (red x)).symm
  exact ⟨y,sub_eq_iff_eq_add'.mp hy⟩

def tail (x : B) : B := (exists_tail x).choose

lemma tail_eq (x : B) : x = teich (red x) + p * tail x := (exists_tail x).choose_spec

lemma tail_unique {x y : B} (h : x = teich (red x) + p * y) : tail x = y :=
  (Ainf.regular p O).left (add_left_cancel ((tail_eq x).symm.trans h))

def digit (n : ℕ) (x : B) := red (tail^[n] x)

lemma digit_0 (x : B) : digit 0 x = red x := by rfl

lemma digit_succ (n) (x : B) : digit (n+1) x = digit n (tail x) := by rfl

lemma expand (x : B) (N : ℕ) :
    x = (∑ n ∈ Finset.range N, p^n * teich (digit n x)) + p^N * tail^[N] x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ, Function.iterate_succ_apply', mul_assoc, add_assoc,
      ← mul_add, digit, ← tail_eq]
    exact ih

lemma digits_zero {x : B} (h : ∀ n, digit n x = 0) : x = 0 := by
  refine (Ainf.whole p O).eq fun n => ?_
  rw [sub_zero,expand x n]
  simp [h,teich_zero]

lemma tail_teich (a : T) : tail (teich a) = 0 :=
  tail_unique (by rw [Ainf.red_teich,mul_zero,add_zero])

lemma tail_zero : tail (0 : B) = 0 := by simpa only [teich_zero] using tail_teich (0 : T)

lemma tail_p (x : B) : tail ((p:B)*x) = x :=
  tail_unique (by rw [Ainf.red_zero.mpr (dvd_mul_right _ _),teich_zero,zero_add])

lemma digit_teich_mul (a : T) (n) (x : B) : digit n (teich a * x) = a * digit n x := by
  induction n generalizing x with
  | zero => rw [digit_0,digit_0,map_mul,Ainf.red_teich]
  | succ n ih =>
    have ht : tail (teich a * x) = teich a * tail x := by
      apply tail_unique
      rw [map_mul,Ainf.red_teich,map_mul,mul_left_comm (p : B), ← mul_add, ← tail_eq]
    rw [digit_succ,digit_succ,ht,ih]

lemma digit_zero (n) : digit n (0 : B) = 0 := by
  induction n with
  | zero => rw [digit_0,map_zero]
  | succ n ih => rwa [digit_succ, tail_zero]

lemma tail_add (x y : B) :
    ∃ a c, ‖emb a‖ = max ‖emb (red x)‖ ‖emb (red y)‖ ∧
      tail (x+y) = tail x + tail y + teich a * c := by
  obtain ⟨a,ha⟩ : ∃ a : T, ‖emb a‖ = max ‖emb (red x)‖ ‖emb (red y)‖ := by
    rcases max_choice ‖emb (red x)‖ ‖emb (red y)‖ with h|h <;> exact ⟨_, h.symm⟩
  obtain ⟨u,hu⟩ := dvd_emb.mpr ((le_max_left ..).trans_eq ha.symm)
  obtain ⟨v,hv⟩ := dvd_emb.mpr ((le_max_right ..).trans_eq ha.symm)
  obtain ⟨c,hc⟩ := Ainf.red_eq.mp
    (show red (teich u + teich v) = red (teich (u+v)) by simp [Ainf.red_teich])
  refine ⟨a,c,ha,tail_unique ?_⟩
  have hx := tail_eq x
  have hy := tail_eq y
  rw [hu,map_mul] at hx
  rw [hv,map_mul] at hy
  rw [map_add,hu,hv, ← mul_add,map_mul]
  linear_combination hx + hy + teich a * hc

namespace Radius

variable (R : Radius)

/-- Weight of a digit. -/
@[expose] def wt (x : B) (n : ℕ) := (p : ℝ)⁻¹ ^ n * ‖emb (digit n x)‖ ^ R.r

lemma wt_nonneg (x : B) (n) : 0 ≤ R.wt x n := by unfold wt; positivity

lemma wt_le_pow (x : B) (n) : R.wt x n ≤ (p : ℝ)⁻¹ ^ n :=
  mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (norm_nonneg _) (norm_emb _) R.pos.le)

lemma wt_le_one (x : B) (n) : R.wt x n ≤ 1 :=
  (R.wt_le_pow x n).trans (pow_le_one₀ (by positivity) (primeFacts p).2.2.2.le)

lemma wt_teich_mul (a : T) (x : B) (n) :
    R.wt (teich a * x) n = ‖emb a‖ ^ R.r * R.wt x n := by
  unfold wt
  rw [digit_teich_mul, map_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_left_comm]

lemma wt_head (x : B) : R.wt x 0 = ‖emb (red x)‖ ^ R.r := by rw [wt,digit_0,pow_zero,one_mul]

lemma wt_succ (x : B) (n) :
    R.wt x (n+1) = (p : ℝ)⁻¹ * R.wt (tail x) n := by
  rw [wt, digit_succ, pow_succ', wt, mul_assoc]

lemma wt_zero (n) : R.wt (0 : B) n = 0 := by simp [wt,digit_zero,Real.zero_rpow R.pos.ne']

private lemma add_bound (n : ℕ) {x y : B} {z : ℝ}
    (hx : ∀ i < n, R.wt x i ≤ z) (hy : ∀ i < n, R.wt y i ≤ z) :
    ∀ i < n, R.wt (x+y) i ≤ z := by
  induction n generalizing x y z with
  | zero => intro i hi; omega
  | succ n ih =>
    obtain ⟨a,c,ha,he⟩ := tail_add x y
    have h0 := (R.wt_nonneg x 0).trans (hx 0 (by omega))
    have h : ‖emb a‖ ^ R.r ≤ z := by
      rw [ha]
      rcases max_choice ‖emb (red x)‖ ‖emb (red y)‖ with hm|hm
      · rw [hm, ← wt_head]; exact hx 0 (by omega)
      · rw [hm, ← wt_head]; exact hy 0 (by omega)
    have hp := (primeFacts p).2
    intro i hi
    cases i with
    | zero =>
      rw [wt_head,map_add,map_add]
      exact (Real.rpow_le_rpow (norm_nonneg _)
        ((IsUltrametricDist.norm_add_le_max ..).trans_eq ha.symm) R.pos.le).trans h
    | succ i =>
      rw [wt_succ, inv_mul_le_iff₀ hp.2.1, he]
      apply ih (ih (fun j hj => ?_) (fun j hj => ?_)) (fun j hj => ?_) i (by omega)
      · rw [← inv_mul_le_iff₀ hp.2.1, ← wt_succ]; exact hx _ (by omega)
      · rw [← inv_mul_le_iff₀ hp.2.1, ← wt_succ]; exact hy _ (by omega)
      · rw [wt_teich_mul]
        exact (mul_le_of_le_one_right (by positivity) (R.wt_le_one ..)).trans
          (h.trans (le_mul_of_one_le_left h0 hp.1.le))

lemma wt_pos {x : B} (hx : x ≠ 0) : ∃ i, 0 < R.wt x i := by
  obtain ⟨i,hi⟩ : ∃ i, digit i x ≠ 0 := by
    by_contra! h; exact hx (digits_zero h)
  have he := (map_ne_zero_iff emb emb_inj).mpr hi
  have hp := (primeFacts p).2.2.1
  exact ⟨i,by unfold wt; positivity⟩

private lemma wt_max (x : B) : ∃ i, ∀ j, R.wt x j ≤ R.wt x i := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx,wt_zero]⟩
  obtain ⟨i,hi⟩ := R.wt_pos hx
  refine continuous_of_discreteTopology.exists_forall_ge' i ?_
  rw [cocompact_eq_atTop]
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (primeFacts p).2.2.2).eventually (gt_mem_nhds hi)] with j hj
  exact (R.wt_le_pow ..).trans hj.le

/-- Witt-Gauss value. -/
def valB (x : B) := R.wt x (R.wt_max x).choose

lemma wt_le (x : B) (i) : R.wt x i ≤ R.valB x := (R.wt_max x).choose_spec i

lemma valB_eq (x : B) : ∃ i, R.valB x = R.wt x i := ⟨_,by unfold valB; rfl⟩

lemma valB_le {x : B} {z : ℝ} (h : ∀ i, R.wt x i ≤ z) : R.valB x ≤ z := h _

lemma valB_nonneg (x : B) : 0 ≤ R.valB x := R.wt_nonneg ..

lemma valB_pos {x : B} (hx : x ≠ 0) : 0 < R.valB x :=
  let ⟨_,hi⟩ := R.wt_pos hx; hi.trans_le (R.wt_le ..)

lemma valB_zero : R.valB (0 : B) = 0 := R.wt_zero _

lemma valB_le_one (x : B) : R.valB x ≤ 1 := R.wt_le_one ..

lemma valB_ultra : IsNonarchimedean (R.valB (p:=p)) :=
  fun x y => R.valB_le fun i =>
    R.add_bound _ (fun k _ => (R.wt_le x k).trans (le_max_left ..))
      (fun k _ => (R.wt_le y k).trans (le_max_right ..)) i (Nat.lt_succ_self _)

lemma valB_teich_mul (a : T) (x : B) :
    R.valB (teich a * x) = ‖emb a‖ ^ R.r * R.valB x := by
  apply le_antisymm
  · refine R.valB_le fun i => ?_
    rw [wt_teich_mul]
    exact mul_le_mul_of_nonneg_left (R.wt_le ..) (by positivity)
  · obtain ⟨i,hi⟩ := R.valB_eq x
    rw [hi, ← wt_teich_mul]
    exact R.wt_le ..

lemma valB_one : R.valB (1 : B) = 1 :=
  (R.valB_le_one _).antisymm (by simpa [wt_head] using R.wt_le (1 : B) 0)

lemma valB_teich (a : T) : R.valB (teich a) = ‖emb a‖ ^ R.r := by
  simpa [valB_one] using R.valB_teich_mul a 1

lemma valB_p_mul (x : B) : R.valB ((p:B)*x) = (p : ℝ)⁻¹ * R.valB x := by
  apply le_antisymm
  · refine R.valB_le ?_
    rintro (_ | i)
    · rw [wt_head,Ainf.red_zero.mpr (dvd_mul_right _ _),map_zero,norm_zero,Real.zero_rpow R.pos.ne']
      exact mul_nonneg (by positivity) (R.valB_nonneg _)
    · rw [wt_succ,tail_p]
      exact mul_le_mul_of_nonneg_left (R.wt_le ..) (by positivity)
  · obtain ⟨i,hi⟩ := R.valB_eq x
    simpa only [hi,wt_succ,tail_p] using R.wt_le ((p:B)*x) (i+1)

lemma valB_p : R.valB (p : B) = (p : ℝ)⁻¹ := by
  simpa [valB_one] using R.valB_p_mul (1 : B)

lemma valB_pow_mul (n : ℕ) (x : B) : R.valB ((p:B)^n*x) = (p : ℝ)⁻¹^n * R.valB x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',mul_assoc,valB_p_mul,ih,pow_succ',mul_assoc]

lemma valB_neg (x : B) : R.valB x = R.valB (-x) := by
  have H (y : B) : R.valB (-y) ≤ R.valB y := by
    have h (n : ℕ) : R.valB ((n:B)*y) ≤ R.valB y := by
      induction n with
      | zero => simpa [valB_zero] using R.valB_nonneg y
      | succ n ih =>
        rw [Nat.cast_succ,add_mul,one_mul]
        exact (R.valB_ultra ..).trans (max_le ih le_rfl)
    by_contra! he
    apply lt_irrefl (R.valB (-y))
    conv_lhs => rw [show -y = ↑(p-1 : ℕ)*y + p*(-y) by rw [Nat.cast_sub (primeFacts p).1.one_lt.le]; ring]
    refine (R.valB_ultra ..).trans_lt (max_lt ((h _).trans_lt he) ?_)
    rw [valB_p_mul]
    exact mul_lt_of_lt_one_left ((R.valB_nonneg y).trans_lt he) (primeFacts p).2.2.2
  exact le_antisymm (by simpa using H (-x)) (H x)

lemma has_wt {x : B} {i} (h : R.wt x i ≠ 0) : R.Has p (R.wt x i) i := by
  have hx : emb (digit i x) ≠ 0 := fun he => h (by
    rw [wt,he,norm_zero, Real.zero_rpow R.pos.ne',mul_zero])
  simpa [wt] using (R.has_p_zpow p i).mul (R.has_teich hx)

lemma wt_lt {x : B} {i j} (hx : x ≠ 0) (hi : R.valB x = R.wt x i) (hj : j ≠ i) :
    R.wt x j < R.valB x := by
  apply (R.wt_le ..).lt_of_ne
  intro h
  have ni := (R.valB_pos hx).ne'
  have hi' : R.Has p (R.valB x) i := by rw [hi]; exact R.has_wt (hi ▸ ni)
  have hj' : R.Has p (R.valB x) j := by rw [← h]; exact R.has_wt (h ▸ ni)
  exact hj (by exact_mod_cast hj'.unique hi')

/-- Multiplicativity: truncate one factor to a sum, and use monomial scaling.
Irrationality gives unique dominance among digits. -/
lemma valB_mul (x y : B) : R.valB (x*y) = R.valB x * R.valB y := by
  by_cases hx : x = 0
  · simp [hx,valB_zero]
  by_cases hy : y = 0
  · simp [hy,valB_zero]
  obtain ⟨i,hi⟩ := R.valB_eq x
  have hp := primeFacts p
  obtain ⟨N,hN,hNi⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    hp.2.2.2).eventually (gt_mem_nhds (mul_pos (R.valB_pos hx) (R.valB_pos hy)))).and
    (eventually_gt_atTop i)).exists
  have scale (j) : R.valB ((p:B)^j * teich (digit j x) * y) = R.wt x j * R.valB y := by
    rw [mul_assoc,valB_pow_mul,valB_teich_mul,wt,mul_assoc]
  have main : R.valB (∑ j ∈ Finset.range N, (p:B)^j * teich (digit j x) * y)
      = R.valB x * R.valB y := by
    rw [R.valB_ultra.apply_sum_eq_of_lt
      (g := fun j => (p:B)^j * teich (digit j x) * y)
      (fun a => (R.valB_neg a).symm) (Finset.mem_range.mpr hNi), scale, hi]
    intro j _ hj
    rw [scale,scale,← hi]
    exact mul_lt_mul_of_pos_right (R.wt_lt hx hi hj) (R.valB_pos hy)
  have rest : R.valB ((p:B)^N * tail^[N] x * y) < R.valB x * R.valB y := by
    rw [mul_assoc,valB_pow_mul]
    exact (mul_le_of_le_one_right (by positivity) (R.valB_le_one _)).trans_lt hN
  conv_lhs => rw [expand x N,add_mul, Finset.sum_mul]
  rw [R.valB_ultra.add_eq_max_of_ne (fun a => (R.valB_neg a).symm)
    (rest.trans_eq main.symm).ne', main, max_eq_left rest.le]

variable (p) in
@[expose] def absB : AbsoluteValue B ℝ where
  toFun := R.valB
  map_mul' := R.valB_mul
  nonneg' := R.valB_nonneg
  eq_zero' x := ⟨fun h => by by_contra hx; exact (R.valB_pos hx).ne' h,
    by rintro rfl; exact R.valB_zero⟩
  add_le' _ _ := R.valB_ultra.add_le R.valB_nonneg

end Radius

scoped instance : IsDomain B := Ainf.witt.injective.isDomain Ainf.witt

lemma digit_map (g : B →+* B) (f : T → T) (h : ∀ a, g (teich a) = teich (f a))
    (n) (x) : digit n (g x) = f (digit n x) := by
  have eq (x) : g x = teich (f (red x)) + p * g (tail x) := by
    conv_lhs => rw [tail_eq x, map_add,h,map_mul,map_natCast]
  have red_eq (x) : red (g x) = f (red x) := by
    conv_lhs => rw [eq x,map_add,Ainf.red_teich,Ainf.red_zero.mpr (dvd_mul_right ..),add_zero]
  induction n generalizing x with
  | zero => exact red_eq x
  | succ n ih =>
    have ht : tail (g x) = g (tail x) := tail_unique (by rw [red_eq]; exact eq x)
    rw [digit_succ,digit_succ,ht,ih]

lemma digit_φ (n) (x : B) : digit n (Ainf.φ x) = digit n x ^ p :=
  digit_map Ainf.φ.toRingHom _ (fun a => by
    change Ainf.φ (teich a) = teich (a^p)
    rw [Ainf.φ_teich,map_pow]) n x

/-- Galois action through functoriality. -/
@[expose] def actB (g : GQp p) : B →+* B := Ainf.map p (galInt g)

lemma actB_teich (g : GQp p) (a) : actB g (teich a) = teich (actTilt g a) := by
  rw [actTilt_eq,actB,Ainf.map_teich]

lemma actB_one (x : B) : actB 1 x = x := by
  rw [actB, show galInt (p:=p) 1 = _ from RingHom.ext (fun a => ?_), Ainf.map_id]
  rw [galInt_apply,one_smul]; rfl

lemma actB_mul (g h : GQp p) (x) : actB (g*h) x = actB g (actB h x) := by
  have he : galInt (g*h) = (galInt g).comp (galInt h) :=
    RingHom.ext fun a => by simp only [galInt_apply,RingHom.comp_apply,mul_smul]
  rw [actB,he,Ainf.map_comp]; rfl

lemma φ_actB (g : GQp p) (x) : Ainf.φ (actB g x) = actB g (Ainf.φ x) :=
  Ainf.φ_map _ _

lemma digit_actB (g : GQp p) (n) (x) : digit n (actB g x) = actTilt g (digit n x) :=
  digit_map _ _ (actB_teich g) n x

namespace Radius

variable (R : Radius)

lemma valB_actB (g : GQp p) (x) : R.valB (actB g x) = R.valB x := by
  have h i : R.wt (actB g x) i = R.wt x i := by rw [wt,digit_actB,norm_actTilt,wt]
  exact le_antisymm (R.valB_le fun i => h i ▸ R.wt_le ..) (R.valB_le fun i => h i ▸ R.wt_le ..)

lemma valB_φ_le (x : B) : R.valB (Ainf.φ x) ≤ R.valB x := by
  refine R.valB_le fun i => le_trans ?_ (R.wt_le x i)
  rw [wt,digit_φ,map_pow,norm_pow,wt]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (pow_le_of_le_one (norm_nonneg _) (norm_emb _) (primeFacts p).1.ne_zero) R.pos.le)
    (by positivity)

end Radius
end OAI.NumberTheory.Transcendence.FF.Construction
