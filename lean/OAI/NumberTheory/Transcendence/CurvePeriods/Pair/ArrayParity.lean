module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.ArrayReplacement

/-!
# Arithmetic arrays with parity

In linking divisibility with quadratic pairs, we also have a parity
condition. We deduce asymptotics including that condition by expansion
into a fixed number of applications of replacement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair

open Lat Arith Ultra Real Finset Function
open scoped Classical

namespace Tray

variable {H ι : Type} [Fintype ι] [Fintype H]

/-! ## Counting arrays -/

/-- The one-coordinate condition with parity. -/
def Par (n : ℕ) (k : ℤ) := ∃ x : ℤ, k = n * (2*x - n)

def HitOne (n : ℕ) (k : ℤ) := (n : ℤ) ∣ k

lemma Par.dvd {n : ℕ} {k : ℤ} (h : Par n k) : HitOne n k :=
  let ⟨_,he⟩ := h; ⟨_,he⟩

variable [DecidableEq H]

def points (A : Tray H ι) (P : ℕ → ℤ → Prop) (B : Box ι) (I : H → Finset ℕ) :=
  {v ∈ Fintype.piFinset I ×ˢ A.L.pts B | ∀ i, P (v.1 i) (A.k i v.2)}

section

variable (A : Tray H ι) (P : ℕ → ℤ → Prop) (B : Box ι) (I : H → Finset ℕ)

lemma mem_points (v) : v ∈ A.points P B I ↔
    (∀ i, v.1 i ∈ I i) ∧ v.2 ≠ 0 ∧ v.2 ∈ B.area ∧ v.2 ∈ A.L.sub ∧
      ∀ i, P (v.1 i) (A.k i v.2) := by
  simp [points, and_assoc]

def value (I : H → Finset ℕ) (f : H → ℕ → ℝ) := ∏ i, ∑ n ∈ I i, f i n

lemma points_value :
    (#(A.points P B I) : ℝ) =
      ∑ x ∈ A.L.pts B, value I (fun i n => if P n (A.k i x) then 1 else 0) := by
  rw [points, ← sum_boole, sum_product_right]
  refine sum_congr rfl fun x _ => ?_
  rw [value, prod_univ_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [prod_boole]; simp

lemma points_sum : (#(A.points HitOne B I) : ℝ) = A.sum B I := by
  rw [points, ← sum_boole, sum_product]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_boole, Tray.count, hits]
  congr! 4

lemma points_le_sum : #(A.points Par B I) ≤ A.sum B I :=
  (A.points_sum B I).symm ▸ Nat.cast_le.mpr (card_le_card (by
    intro x hx
    obtain ⟨hm,h⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hm,fun i => Par.dvd (h i)⟩))

lemma expected_value :
    A.expected B I = B.vol * A.L.dens * value I (fun _ n => (n : ℝ)⁻¹) := by
  simp [expected,value,prod_univ_sum,model,rate,div_eq_mul_inv,mul_assoc,mul_sum]

end

/-! ## Expanding by a three-term identity -/

namespace Parity

def odds (s : Finset ℕ) := {n ∈ s | Odd n}
def doubled (s : Finset ℕ) := s.image (fun n => 2*n)

lemma interval_odds {s : Finset ℕ} (h : Ray.Interval s) : Ray.Interval (odds s) := by
  intro x hx y hy b d e hd he hb hl hu
  simp only [odds, mem_filter] at hx hy hb ⊢
  exact ⟨h x hx.1 y hy.1 b d e hd he hb.1 hl hu,(Nat.odd_mul.mp hb.2).1.mul he⟩

lemma interval_doubled {s : Finset ℕ} (h : Ray.Interval s) : Ray.Interval (doubled s) := by
  intro x hx y hy b d e hd he hb hl hu
  obtain ⟨x₁,hx₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y₁,hy₁,rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,eq⟩ := mem_image.mp hb
  have hb' : Even b :=
    (Nat.even_mul.mp (eq ▸ even_two_mul z)).resolve_right (Nat.not_even_iff_odd.mpr hd)
  obtain ⟨a,rfl⟩ := even_iff_two_dvd.mp hb'
  rw [mul_assoc] at hl hu eq
  obtain rfl := mul_left_cancel₀ (by decide) eq
  exact mem_image.mpr ⟨a*e, h x₁ hx₁ y₁ hy₁ a d e hd he hz (by omega) (by omega), (mul_assoc ..).symm⟩

variable {D : Cut} {N : Fam ℝ} {s : Fam (Finset ℕ)}

lemma sized_odds (h : Ray.Sized D s N) : Ray.Sized D (odds s) N :=
  h.subset (always fun hm => (mem_filter.mp hm).1)

lemma sized_doubled (h : Ray.Sized D s N) : Ray.Sized D (doubled s) N := by
  refine ⟨h.pos, fun n hn => ?_⟩
  simp only [doubled,mem_image,ev_exists,ev_and] at hn
  obtain ⟨m,hm,e⟩ := hn
  scale_lp [e,h.size m hm]

def shift (s : Finset ℕ) : Fin 3 → Finset ℕ
  | 0 => doubled s
  | 1 => odds s
  | 2 => doubled (odds s)

def sign : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1
  | 2 => -2

def shifted (I : H → Finset ℕ) (j : H → Fin 3) (i : H) := shift (I i) (j i)

omit [DecidableEq H] [Fintype H] in
lemma narrow {I : Fam (H → Finset ℕ)} (h : Narrow N I) (j : H → Fin 3) :
    Narrow N (shifted I j) where
  sized i := by
    simp only [shifted]
    have hh := h.sized i
    generalize j i = k
    fin_cases k
    · exact sized_doubled hh
    · exact sized_odds hh
    · exact sized_doubled (sized_odds hh)
  interval i := by
    filter_upwards [h.interval i] with _ hh
    rw [shifted]
    generalize j i = k
    fin_cases k
    · exact interval_doubled hh
    · exact interval_odds hh
    · exact interval_doubled (interval_odds hh)

def coeff (j : H → Fin 3) := ∏ i, sign (j i)

def adjust (f : ℕ → ℝ) (n : ℕ) :=
  f (2*n) + if Odd n then f n - 2 * f (2*n) else 0

lemma adjust_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ s, adjust f n = ∑ u, sign u * ∑ n ∈ shift s u, f n := by
  have sum_double (w : Finset ℕ) : ∑ n ∈ doubled w, f n = ∑ n ∈ w, f (2*n) :=
    sum_image (fun _ _ _ _ he => mul_left_cancel₀ (by decide) he)
  simp only [adjust, sum_add_distrib, ← sum_filter, sum_sub_distrib, ← mul_sum,
    Fin.sum_univ_three, sign, shift, odds, sum_double]
  ring

lemma adjust_value (I : H → Finset ℕ) (f : H → ℕ → ℝ) :
    value I (fun i => adjust (f i)) = ∑ j, coeff j * value (shifted I j) f := by
  simp only [value, adjust_sum, Fintype.prod_sum, prod_mul_distrib, coeff, shifted]

lemma par_even {n : ℕ} {k : ℤ} (hn : Even n) :
    Par n k ↔ HitOne (2*n) k := by
  obtain ⟨a,rfl⟩ := hn
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x-a, by push_cast; ring⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x+a, by push_cast; ring⟩

lemma hit {n : ℕ} {k : ℤ} (h : HitOne (2*n) k) : HitOne n k :=
  dvd_trans (Int.ofNat_dvd.mpr (dvd_mul_left ..)) h

lemma par_odd {n : ℕ} {k : ℤ} (hn : Odd n) :
    Par n k ↔ HitOne n k ∧ ¬ HitOne (2*n) k := by
  by_cases h : HitOne n k
  case neg => exact iff_of_false (fun hp => h hp.dvd) (fun hp => h hp.1)
  simp only [h,true_and]
  obtain ⟨m,rfl⟩ := h
  have nz : (n : ℤ) ≠ 0 := by rcases hn with ⟨a,rfl⟩; omega
  rw [HitOne,Nat.cast_mul,Nat.cast_ofNat,mul_comm 2,mul_dvd_mul_iff_left nz]
  simp only [Par, mul_right_inj' nz]
  obtain ⟨a,rfl⟩ := hn
  exact ⟨fun ⟨x,e⟩ => by omega, fun h => ⟨(m+1)/2+a, by omega⟩⟩

lemma adjust_hit (k : ℤ) :
    (fun n => if Par n k then 1 else 0) = adjust (fun n => if HitOne n k then 1 else 0) := by
  ext n
  by_cases hn : Odd n
  · by_cases hd : HitOne (2*n) k
    · norm_num [adjust,hn,par_odd hn,hd,hit hd]
    · simp [adjust,hn,par_odd hn,hd]
  · simp [adjust,hn,par_even (Nat.not_odd_iff_even.mp hn)]

lemma adjust_model : (fun n : ℕ => (2*(n : ℝ))⁻¹) = adjust (fun n => (n : ℝ)⁻¹) := by
  ext n
  by_cases hn : Odd n <;> simp [adjust,hn]
  ring

variable (A : Tray H ι) (B : Box ι) (I : H → Finset ℕ)

lemma expand :
    (#(A.points Par B I) : ℝ) = ∑ j, coeff j * A.sum B (shifted I j) := by
  simp only [← points_sum, points_value, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← adjust_value]
  exact congrArg (value I) (funext fun i => adjust_hit _)

lemma expand_model :
    B.vol * A.L.dens * (∏ i, ∑ n ∈ I i, (2 * (n : ℝ))⁻¹) =
      ∑ j, coeff j * A.expected B (shifted I j) := by
  change _ * value I (fun _ n => (2 * (n : ℝ))⁻¹) = _
  rw [adjust_model, adjust_value, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [expected_value,mul_left_comm]

end Parity

variable {N G J : Fam ℝ} {A : Fam (Tray H ι)}

local notation "dH" => Fintype.card H
local notation "C" => subpower N
local notation "F" => subpower (log N)

lemma Law.parity [Nonempty H] [Nontrivial ι] [GonLaws.{0}] (h : Law N A) (hu : Ev A.Joint)
    {I : Fam (H → Finset ℕ)} (hs : Narrow N I)
    {B : Fam (Box ι)} (hB : Box.Moderate F B) :
    #(A.points Par B I) - B.vol * A.L.dens * (∏ i, ∑ n ∈ I i, (2 * (n : ℝ))⁻¹)
      ≪≪[F] N ^ dH := by
  simp only [Parity.expand, Parity.expand_model, ← sum_sub_distrib, ← mul_sub]
  exact Saving.sum (fun j _ => (h.replace hu (Parity.narrow hs j) hB).const_mul _)
    (by price [h.large])

/-! ## Real intervals of moduli -/

def segment (a b : ℝ) := Icc (⌈max a 1⌉₊) (⌊b⌋₊)

section

variable {a b : ℝ} {n : ℕ}

lemma mem_segment : n ∈ segment a b ↔ 0 < n ∧ a ≤ n ∧ n ≤ b := by
  rw [segment, mem_Icc]
  scale_lp

lemma interval_segment (a b : ℝ) : Ray.Interval (segment a b) := by
  intro x hx y hy _ _ _ _ _ _ hl hu
  exact mem_Icc.mpr ⟨(mem_Icc.mp hx).1.trans hl,hu.trans (mem_Icc.mp hy).2⟩

lemma card_segment (ha : 0 ≤ a) (hb : a ≤ b) :
    |#(segment a b) - (b-a)| ≤ 2 := by
  rw [segment, Nat.card_Icc]
  scale_lp [ha,hb]

end

lemma sized_segment {a b : Fam ℝ} {D : Cut} (h : Ev (0 < N)) (hp : Ev (0 ≤ a))
    (ha : N ≪[D] a) (hb : b ≪[D] N) :
    Ray.Sized D (segment a b) N :=
  ⟨h,fun _ hm => by simp only [mem_segment] at hm; scale_lp [hm,h,hp,ha,hb]⟩

/-! ## Smoothed density of arrays -/

def window (N a r : ℝ) := segment ((a-r)*N) ((a+r)*N)

def jac (a : H → ℝ) := ∏ i, (2 * a i)⁻¹

abbrev Param (H ι : Type) := (H → ℝ) × (ι → ℝ)

def around (A : Tray H ι) (N : ℝ) (u : Param H ι) (r : ℝ) :=
  A.points Par (Box.ball u.2 r) (fun i => window N (u.1 i) r)

/-- Local density specification. -/
def Local (A : Tray H ι) (N δ : ℝ) : Prop :=
  ∀ u : Param H ι, ‖u‖ ≤ δ⁻¹ → (∀ i, δ ≤ u.1 i) →
    |#(A.around N u (δ^4)) / N ^ dH /
      ((2*δ^4) ^ dH * (2*δ^4) ^ Fintype.card ι) - jac u.1| ≤ δ * jac u.1

private lemma relative_prod {α : Type*} {s : Finset α}
    {δ : Fam ℝ} (hd : Ev (δ ≠ 0)) (hd' : δ ≪[base] 1)
    {f g : Fam (α → ℝ)} (h : ∀ i ∈ s, f i - g i ≪≪[base] δ * g i) :
    (∏ i ∈ s, f i) - ∏ i ∈ s, g i ≪≪[base] δ * ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sub_self]; price [hd]
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    specialize ih (fun j hj => h j (mem_insert_of_mem hj))
    specialize h i (mem_insert_self ..)
    simp only [show ∀ a b c d : ℝ, a*b-c*d = a*(b-d)+(a-c)*d by intros; ring]
    scale_lp [h,ih,hd']

private lemma window_mass {a δ r : Fam ℝ} (hd : δ ≪[base] 1)
    (hN : Ev (0 < N)) (ha : Ev (0 < a)) (hp : Ev (0 ≤ r))
    (hr : r ≪≪[base] δ * a) (hw : 1 ≪≪[base] δ * r * N) :
    (∑ n ∈ window N a r, (2 * (n:ℝ))⁻¹) - 2*r * (2*a)⁻¹
      ≪≪[base] δ * (2*r * (2*a)⁻¹) := by
  let I : Fam (Finset ℕ) := window N a r
  have hcard : ↑(#I) - 2*r*N ≪[base] 1 := by
    apply price_via 2 (.of_abs_le ?_) (.const _)
    have hb : Ev (r ≤ a) := by price [ha,hd,hr]
    filter_upwards [hb,hp,hN] with _ hb' hp' hn
    rw [show 2*r*N = (a+r)*N - (a-r)*N by ring]
    exact card_segment (mul_nonneg (sub_nonneg.mpr hb') hn.le)
      (mul_le_mul_of_nonneg_right (by linarith) hn.le)
  have err : ∑ n ∈ I, ((2 * (n:ℝ))⁻¹ - (2*a*N)⁻¹)
      ≪≪[base] δ * (2*r * (2*a)⁻¹) := by
    refine saving_sum_unit (δ * (2*a*N)⁻¹) (by price [hw,hr])
      (by scale_lp [hw,hcard,hd]) (fun n hn _ => ?_)
    simp only [I, window, mem_segment] at hn
    have e : Ev (((2 * (n:ℝ))⁻¹ - (2*a*N)⁻¹) * (2*n) * (2*a*N) = 2*a*N - 2*n) := by
      filter_upwards [hn,ha,hN] with _ ht ha' hN'
      have := ht.1
      field_simp
    have hh : |2*a*N - 2*n| ≪≪[base] δ * (2*a*N) := by
      have hl : Ev (|2*a*N - 2*n| ≤ 2*r*N) := by scale_lp [hn]
      price [hl,hr,hN]
    scale_lp [hh,e,hd]
  have other : (↑(#I) - 2*r*N) * (2*a*N)⁻¹ ≪≪[base] δ * (2*r * (2*a)⁻¹) := by
    price [hcard,hw,hr]
  refine (err.add other).congr_left ?_
  filter_upwards [hN,ha] with _ hp' ha'
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  dsimp only [I]
  field_simp
  ring

variable [Nonempty H] [Nontrivial ι] [GonLaws.{0}]

private lemma local_subpower (h : Law N A) (hu : Ev A.Joint)
    (he : Ev (A.L.dens = N ^ dH))
    {δ : Fam ℝ} (hp : Ev (0 < δ)) (hs : δ ≪≪[base] 1) (hd : δ ≍[F] 1) :
    Ev (A.Local N δ) := by
  let r : Fam ℝ := δ ^ 4
  have hr : r ≍[F] 1 := by price [hd] unfold [r]
  have hrp : Ev (0 < r) := by price [hp] unfold [r]
  unfold Local
  refine ev_forall.mpr fun u => ev_imp.mpr fun hb => ev_imp.mpr fun hl => ?_
  have coord (i : H) :
      u.1 i ≍[F] 1 ∧ Ev (0 < u.1 i) ∧ r ≪≪[base] δ * u.1 i := by
    have hlo : Ev (δ ≤ u.1 i) := hl.mono fun _ ht => ht i
    have upper : Ev (|u.1 i| ≤ δ⁻¹) :=
      hb.mono fun _ ht => (norm_le_pi_norm _ _).trans ((le_max_left ..).trans ht)
    scale_lp [hp,hlo,hd,upper,hs] unfold [r]
  let I : Fam (H → Finset ℕ) := fun i => window N (u.1 i) r
  have narrow : Narrow N I :=
    ⟨fun i => sized_segment (h.large.gt 0)
      (by scale_lp [coord i, hs, h.large])
      (by scale_lp [coord i, hs])
      (by scale_lp [coord i, hs]),
      fun _ => always (interval_segment _ _)⟩
  let B : Fam (Box ι) := Box.ball u.2 r
  have hB : Box.Moderate F B :=
    Box.moderate_ball (.trans (.of_norm_le (hb.mono fun _ ht => (le_max_right ..).trans ht))
      (by price [hd])) hr.1
  have volume : Ev (B.vol = (2*r)^Fintype.card ι) :=
    hrp.mono fun _ ht => Box.vol_ball _ ht.le
  have hjp : Ev (0 < jac u.1) := by
    filter_upwards [hl,hp] with _ ht hp'
    exact prod_pos fun i _ => inv_pos.mpr (mul_pos (by norm_num) (hp'.trans_le (ht i)))
  have hj : jac u.1 ≍[F] 1 := by
    unfold jac
    simpa using comparable_prod_pow (v := univ)
      (show ∀ i ∈ univ, (2 * u.1 i)⁻¹ ≍[F] 1 from fun i _ => by price [(coord i).1])
  have hr2 (m : ℕ) : (2*r)^m ≍[F] 1 := by
    simpa using (show 2*r ≍[F] 1 by price [hr]).pow m
  have mass := relative_prod (s := univ) (by price [hp]) hs.price
    (fun i _ => window_mass hs.price (h.large.gt 0) (coord i).2.1
      (by price [hrp]) (coord i).2.2 (by price [hd,hr,h.large.gap_log]))
  simp only [prod_mul_distrib, prod_const, card_univ, ← mul_pow] at mass
  let Z : Fam ℝ := N ^ dH * ((2*r)^dH * (2*r)^(Fintype.card ι))
  let M : Fam ℝ := ∏ i, ∑ n ∈ I i, (2 * (n:ℝ))⁻¹
  have error : #(A.points Par B I) - B.vol * A.L.dens * M
      ≪≪[base] Z * δ * jac u.1 :=
    ((h.parity hu narrow hB).trans_price (by
      price [hr2 dH,hr2 (Fintype.card ι),hd,hj] unfold [Z])).mono (base_le _)
  have mismatch : B.vol * A.L.dens * (M - (2*r)^dH * jac u.1)
      ≪≪[base] Z * δ * jac u.1 := by
    price [mass,volume,he,h.large,hrp] unfold [Z,M,jac,I]
  have total : #(A.around N u r) - Z * jac u.1 ≪≪[base] Z * δ * jac u.1 := by
    refine (error.add mismatch).congr_left ?_
    filter_upwards [volume,he] with _ hv he'
    rw [hv,he']
    dsimp only [Z,around,B,I]
    ring
  filter_upwards [total.lt,h.large.gt 0,hrp,hjp,hp] with _ he' hn hr' hj' hp'
  have hz : 0 < Z := by unfold Z; positivity
  rw [abs_of_pos (mul_pos (mul_pos hz hp') hj')] at he'
  rw [← div_mul_eq_div_div]
  change |(#(A.around N u r) : ℝ) / Z - _| ≤ _
  rw [div_sub' hz.ne', abs_div, abs_of_pos hz, div_le_iff₀ hz]
  exact he'.le.trans_eq (by ring)

lemma Law.local_scale (h : Law N A) (hu : Ev A.Joint)
    (he : Ev (A.L.dens = N ^ dH)) :
    ∃ δ : Fam ℝ, Ev (0 < δ) ∧ δ ≪≪[F] 1 ∧ δ ≍[power (log N)] 1 ∧ Ev (A.Local N δ) := by
  obtain ⟨ε,hε,hp⟩ := underspill_power (p := fun r => A.Local N (r⁻¹)) h.large.log
    (fun _ hg => local_subpower h hu he (by price [hg]) (by price [hg]) (by price [hg]))
  exact ⟨_, by price [h.large.log], by price [h.large.log] scale [hε],
    by price [h.large.log] scale [hε],hp⟩

end Tray
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair
