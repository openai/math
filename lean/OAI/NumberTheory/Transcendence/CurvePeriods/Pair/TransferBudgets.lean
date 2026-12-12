module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.ArrayParity
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Integral estimates for transfer

When integrating an error, we can pay using any nonnegative budget energy
of bounded total integral. We will need control despite a Jacobian singularity
near the boundary of the positive orthant. We give here the estimates to do
this using volumes of slabs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair

open Arith Ultra MeasureTheory Real
open scoped Classical Finset

namespace Ultra

variable {α : Type*} [MeasureSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Energy (g : Fam (α → ℝ)) : Prop where
  ok : Ev ((∀ x, 0 ≤ g x) ∧ Integrable g)
  cost : (∫ x, g x) ≪[base] 1

private lemma charge_integral {f : α → E} {g : α → ℝ} (hf : 0 < ‖∫ x, f x‖)
    (nn : ∀ x, 0 ≤ g x) (hg : Integrable g) :
    ∃ x, 0 < ‖f x‖ ∧ ‖∫ x, f x‖ * g x ≤ ‖f x‖ * ((∫ x, g x) + 1) := by
  by_contra! h
  have hp : 0 < (∫ x, g x) + 1 := add_pos_of_nonneg_of_pos (integral_nonneg nn) zero_lt_one
  have hh : ‖∫ x, f x‖ ≤ ∫ x, ‖∫ x, f x‖ * g x / ((∫ x, g x) + 1) := by
    refine norm_integral_le_of_norm_le ((hg.const_mul _).div_const _) (.of_forall fun x => ?_)
    by_cases hx : 0 < ‖f x‖
    · exact (le_div_iff₀ hp).mpr (h x hx).le
    · exact (not_lt.mp hx).trans (div_nonneg (mul_nonneg hf.le (nn x)) hp.le)
  rw [integral_div, integral_const_mul, le_div_iff₀ hp] at hh
  linarith

variable {g g' : Fam (α → ℝ)}

lemma Energy.charge (hg : Energy g)
    {f : Fam (α → E)} (hf : Ev (‖∫ x, f x‖ ≠ 0)) :
    ∃ x : Fam α, Ev (‖f x‖ ≠ 0) ∧ ‖∫ x, f x‖ * g x ≪[base] ‖f x‖ := by
  obtain ⟨x,hx⟩ := ev_exists.mp ((hf.and hg.ok).mono fun _ hi =>
    charge_integral ((norm_nonneg _).lt_of_ne (Ne.symm hi.1)) hi.2.1 hi.2.2)
  have nn : Ev (0 ≤ g x) := hg.ok.mono fun _ hi => hi.1 x
  exact ⟨x, hx.mono (fun _ hi => hi.1.ne'),
    by price [nn, (ev_and.mp hx).2, hg.cost, always (norm_nonneg (∫ y, f y))]⟩

lemma Energy.constant {g : α → ℝ} (nn : ∀ x, 0 ≤ g x) (hg : Integrable g) : Energy g :=
  ⟨always ⟨nn,hg⟩,.const _⟩

variable {J : Type*} [Fintype J]

lemma Energy.sum {g : Fam (J → α → ℝ)} (hg : ∀ i : J, Energy (g i)) :
    Energy (fun x => ∑ i, g i x) := by
  have ha := ev_forall_static.mpr fun i => (hg i).ok
  constructor
  · filter_upwards [ha] with _ hi
    exact ⟨fun x => Finset.sum_nonneg (fun i _ => (hi i).1 x),
      integrable_finsetSum _ fun i _ => (hi i).2⟩
  · refine (Price.sum (s := Finset.univ) (fun i _ => (hg i).cost)).congr_left ?_
    filter_upwards [ha] with _ hi
    rw [integral_finsetSum _ (fun i _ => (hi i).2)]

lemma Energy.multi {g : Fam (J → α → ℝ)} (hg : ∀ i : J, Energy (g i))
    {f : Fam (α → E)} (hf : Ev (‖∫ x, f x‖ ≠ 0)) :
    ∃ x : Fam α, Ev (‖f x‖ ≠ 0) ∧ ∀ i : J, ‖∫ x, f x‖ * g i x ≪[base] ‖f x‖ := by
  obtain ⟨x,hx,h⟩ := (Energy.sum hg).charge hf
  refine ⟨x,hx,fun i => Price.trans (Price.mul (.refl _) ?_) h⟩
  apply Price.of_le ((hg i).ok.mono fun _ hi => hi.1 _)
  filter_upwards [ev_forall_static.mpr (fun i => (hg i).ok)] with _ hi
  exact Finset.single_le_sum (fun i _ => (hi i).1 _) (Finset.mem_univ _)

end Ultra

namespace Tray

/-! ## Projections and slab volumes -/

variable {H ι : Type} [Fintype H] [Fintype ι]

abbrev Rows (H ι : Type) [Fintype H] [Fintype ι] := (ι → ℝ) →L[ℝ] H → ℝ

/-- Uniformly bounded with each row uniformly nondegenerate. -/
structure Frame (K : Fam (Rows H ι)) : Prop where
  bound : ‖K‖ ≪[base] 1
  lift : ∀ i : H, ∃ v : Fam (ι → ℝ), Ev (K v i = 1) ∧ ‖v‖ ≪[base] 1

lemma Frame.disp {K : Fam (Rows H ι)} (h : Frame K)
    (i : H) (x y : Fam (ι → ℝ)) :
    K x i - K y i ≪[base] dist x y := by
  have hh : Ev (|K x i - K y i| ≤ ‖K‖ * dist x y) :=
    always ((norm_le_pi_norm (K x - K y) i).trans (by rw [← map_sub, dist_eq_norm]; exact K.le_opNorm _))
  price [hh,h.bound]

def slab (K : Rows H ι) (R : ℝ) (i : H) (b r : ℝ) :=
  {x | ‖x‖ ≤ R ∧ |K x i - b| ≤ r}

section

variable (K : Rows H ι) (R : ℝ) (i : H) (b : ℝ)

lemma slab_meas (r : ℝ) : MeasurableSet (slab K R i b r) := by
  change MeasurableSet ({x | ‖x‖ ≤ R} ∩ {x | |K x i - b| ≤ r})
  exact MeasurableSet.inter (measurableSet_le (by fun_prop) measurable_const)
    (measurableSet_le (by fun_prop) measurable_const)

lemma slab_finite (r : ℝ) : volume (slab K R i b r) < ⊤ := by
  refine (measure_mono ?_).trans_lt (show volume (Metric.closedBall 0 R) < ⊤ from measure_closedBall_lt_top)
  exact fun x hx => by simpa using hx.1

private lemma slab_size {r : ℝ} (hr : 0 < r) {v : ι → ℝ} (hv : K v i = 1)
    {M : ℝ} (hb : ‖v‖ ≤ M) :
    volume.real (slab K R i b r) / r ≤
      3 * volume.real (Metric.closedBall (0 : ι → ℝ) (R+M)) := by
  let s := Finset.range ⌈1/(3*r)⌉₊
  let t (n : ℕ) := n * (3*r)
  let f (n : ℕ) := (fun x => x + t n • v) ⁻¹' slab K R i b r
  have strip {n x} (hx : x ∈ f n) : |K x i + t n - b| ≤ r := by
    have hz := hx.2
    simpa [hv] using hz
  have dis : Set.PairwiseDisjoint ↑s f := by
    intro n _ m _ ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨ha,hb'⟩ := abs_le.mp (strip hx)
    obtain ⟨hc,hd⟩ := abs_le.mp (strip hy)
    dsimp only [t] at *
    rcases lt_or_gt_of_ne ne with h|h
    · have le : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      nlinarith
    · have le : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      nlinarith
  have sub : (⋃ n ∈ s, f n) ⊆ Metric.closedBall 0 (R+M) := by
    refine Set.iUnion₂_subset fun n hn x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right]
    have ht : t n < 1 :=
      (lt_div_iff₀ (by positivity)).mp (Nat.lt_ceil.mp (Finset.mem_range.mp hn))
    calc
      ‖x‖ ≤ ‖x + t n • v‖ + ‖t n • v‖ := by simpa using norm_sub_le (x + t n • v) (t n • v)
      _ ≤ R + M := add_le_add hx.1 (by
        rw [norm_smul, Real.norm_of_nonneg (by unfold t; positivity)]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.le).trans hb)
  have hi := measureReal_mono (μ := volume) sub measure_closedBall_lt_top.ne
  have eq (n) : volume (f n) = volume (slab K R i b r) := measure_preimage_add_right ..
  rw [measureReal_biUnion_finset dis (fun _ _ => (slab_meas ..).preimage (by fun_prop))
    (fun n _ => by rw [eq]; exact (slab_finite ..).ne)] at hi
  simp only [measureReal_def, eq, Finset.sum_const, s, Finset.card_range, nsmul_eq_mul] at hi
  rw [show ∀ a : ℝ, a/r = 3 * (1/(3*r) * a) by intros; field_simp]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (Nat.le_ceil _) measureReal_nonneg).trans hi) (by norm_num)

end

def slabEnergy (K : Rows H ι) (R : ℝ) (i : H) (b r : ℝ) :=
  (slab K R i b r).indicator (fun _ => r⁻¹)

lemma Frame.energy {K : Fam (Rows H ι)} (h : Frame K) (R : ℝ) (i : H)
    (b : Fam ℝ) {r : Fam ℝ} (hr : Ev (0 < r)) :
    Energy (slabEnergy K R i b r) where
  ok := by
    filter_upwards [hr] with _ hp
    exact ⟨fun _ => Set.indicator_nonneg (fun _ _ => by positivity) _,
      (integrable_indicator_iff (slab_meas ..)).mpr (integrableOn_const (slab_finite ..).ne)⟩
  cost := by
    obtain ⟨v,hv,hb⟩ := h.lift i
    obtain ⟨M,_,hm⟩ := hb.bound
    simp only [slabEnergy, integral_indicator (slab_meas ..), setIntegral_const, smul_eq_mul,
      ← div_eq_mul_inv]
    apply Price.trans (.of_le (hr.mono fun _ hi => div_nonneg measureReal_nonneg hi.le) ?_)
      (.const (3 * volume.real (Metric.closedBall (0 : ι → ℝ) (R + M))))
    filter_upwards [hr,hv,hm] with _ hp hv' hm'
    exact slab_size _ _ _ _ hp hv' (by simpa using hm')

/-! ## Axis Jacobian companion -/

def companion (R : ℝ) (a : H → ℝ) :=
  ∏ i, (Set.Ioc 0 R).indicator (fun x => x ^ (-1 + 1 / (Fintype.card H : ℝ))) (a i)

variable [Nonempty H] {D : Cut}

lemma energy_companion (R : ℝ) : Energy (companion (H := H) R) :=
  Energy.constant (fun a =>
    Finset.prod_nonneg fun _ _ => Set.indicator_nonneg
      (fun _ hx => Real.rpow_nonneg hx.1.le _) _) (by
        unfold companion
        refine Integrable.fintype_prod (fun i => (integrable_indicator_iff measurableSet_Ioc).mpr
          (intervalIntegral.intervalIntegrable_rpow' ?_).1)
        have : 0 < (Fintype.card H : ℝ) := by positivity
        exact lt_add_of_pos_right _ (by positivity))

local notation "dH" => Fintype.card H

lemma companion_forces {a : Fam (H → ℝ)} {R : ℝ} (ha : Ev (∀ i, a i ∈ Set.Ioc 0 R))
    (h : ∀ i : H, companion R a / (a i)^2 ≪[D] jac a) :
    (∀ i : H, a i ≍[D] 1) ∧ companion R a ≍[D] 1 ∧ jac a ≍[D] 1 := by
  let p : Fam ℝ := ∏ i, a i
  have hn (i : H) : Ev (0 < a i) := ha.mono fun _ ht => (ht i).1
  have hu (i : H) : a i ≪[D] 1 := by
    price [hn i, show Ev (a i ≤ R) from ha.mono fun _ ht => (ht i).2]
  have hp : Ev (0 < p) := ha.mono fun _ ht => Finset.prod_pos fun i _ => (ht i).1
  have hc : Ev (companion R a = p⁻¹ * p ^ (1 / (dH : ℝ))) := by
    filter_upwards [ha,hp] with _ ht hp'
    rw [← rpow_neg_one, ← rpow_add hp']
    unfold p
    rw [← finsetProd_rpow _ _ (fun i _ => (ht i).1.le)]
    exact Finset.prod_congr rfl (fun i _ => Set.indicator_of_mem (ht i) _)
  have hj : jac a ≍[D] p⁻¹ := by
    simp only [jac,p, ← Finset.prod_inv_distrib]
    apply Comparable.prod
    intro i _
    price
  have hd : 0 < (dH : ℝ) := by positivity
  have pl : 1 ≪[D] p := by
    have prod : companion R a ^ dH / p^2 ≪[D] (p⁻¹)^dH := by
      simpa [Finset.prod_div_distrib, Finset.prod_pow, p] using
        Price.prod (s := Finset.univ) (fun i _ => (h i).trans hj.1)
    price [prod,hc,hp] scale [hd]
  have pu : p ≪[D] 1 := Price.prod_bound fun i _ => hu i
  have hj' : jac a ≍[D] 1 := by price [pl,pu,hj]
  have hc' : companion R a ≍[D] 1 := by price [pl,pu,hc,hp] scale [hd]
  exact ⟨fun i => by price [hu i,h i,hc',hj',hn i],hc',hj'⟩

/-! ## Error integration criterion -/

def Cell (K : Rows H ι) (u : Param H ι) :=
  ∀ i, 0 < u.1 i ∧ |K u.2 i| < (u.1 i)^2

def Zone (K : Rows H ι) (R : ℝ) (u : Param H ι) :=
  ‖u‖ ≤ R ∧ ∀ i, 0 < u.1 i ∧ |K u.2 i| ≤ 2 * (u.1 i)^2

def Clear (K : Rows H ι) (δ : ℝ) (u : Param H ι) :=
  ∀ i, δ < |(|K u.2 i|) - (u.1 i)^2|

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Frame.saving {K : Fam (Rows H ι)} (h : Frame K)
    {f : Fam (Param H ι → E)} (hf : Ev (Integrable f))
    {δ : Fam ℝ} (hp : Ev (0 < δ)) (hd : δ ≪≪[D] 1) (R : ℝ)
    (rough : ∀ u : Fam (Param H ι), Ev (f u ≠ 0) →
      Ev (Zone K R u) ∧ ‖f u‖ ≪[D] jac u.1)
    (fine : ∀ u : Fam (Param H ι), Ev (Zone K R u) → (∀ i : H, u.1 i ≍[D] 1) →
      Ev (Clear K δ u) → ‖f u‖ ≪≪[D] 1) :
    ‖∫ u, f u‖ ≪≪[D] 1 := by
  by_contra hn
  have ht : 1 ≪[D] ‖∫ a, ∫ w, f (a,w)‖ :=
    (not_saving.mp hn).congr_right (hf.mono fun _ hi => congrArg _ (integral_prod _ hi))
  obtain ⟨a,ha,hs⟩ := (energy_companion (H := H) R).charge
    (f := fun a => ∫ w, f (a,w)) (by price [ht])
  have hb : companion R a ≪[D] ‖∫ w, f (a,w)‖ := by price [ht, hs]
  have ar : Ev (∀ i, a i ∈ Set.Ioc 0 R) := by
    obtain ⟨w,hw⟩ := ev_exists.mp (ha.mono fun _ ht =>
      exists_ne_zero_of_integral_ne_zero (norm_ne_zero_iff.mp ht))
    filter_upwards [(rough (a,w) hw).1] with _ hz i
    exact ⟨(hz.2 i).1, le_trans (le_trans (le_abs_self _) (norm_le_pi_norm a i))
      ((le_max_left ..).trans hz.1)⟩
  have ap (i : H) : Ev (0 < a i) := ar.mono fun _ ht => (ht i).1
  let bank : Fam (H × Option Bool → (ι → ℝ) → ℝ) := fun j => match j with
    | (i, none) => slabEnergy K R i 0 (2*(a i)^2)
    | (i, some b) => slabEnergy K R i (if b then (a i)^2 else -((a i)^2)) δ
  have ok : ∀ j, Energy (bank j)
    | (i, none) => h.energy R i 0 (by price [ap i])
    | (i, some _) => h.energy R i _ hp
  obtain ⟨w,hw,hpays⟩ := Energy.multi (g := bank) ok ha
  obtain ⟨hz,hu⟩ := rough (a,w) (by simpa using hw)
  change ‖f (a,w)‖ ≪[D] jac a at hu
  have wr : Ev (‖w‖ ≤ R) := hz.mono fun _ ht => (le_max_right ..).trans ht.1
  have heavy (i : H) : companion R a / (a i)^2 ≪[D] ‖f (a,w)‖ := by
    have e : Ev (bank (i,none) w = (2*(a i)^2)⁻¹) := by
      filter_upwards [hz,wr] with _ hz' wr'
      exact Set.indicator_of_mem (show w ∈ slab K R i 0 (2*(a i)^2) from
        ⟨wr',by rw [sub_zero]; exact (hz'.2 i).2⟩) (fun _ => (2*(a i)^2)⁻¹)
    price [e,hpays (i,none),hb]
  obtain ⟨ac,hc,hj⟩ := companion_forces ar (fun i => (heavy i).trans hu)
  have clear : Ev (Clear K δ (a,w)) := by
    refine ev_forall_static.mpr fun i => ?_
    by_contra! he
    have alt : Ev (bank (i,some true) w = δ⁻¹ ∨ bank (i,some false) w = δ⁻¹) := by
      filter_upwards [he,wr] with _ he' wr'
      by_cases ht : 0 ≤ K w i
      · left
        change slabEnergy K R i ((a i)^2) δ w = _
        rw [slabEnergy, Set.indicator_of_mem]
        exact ⟨wr',by simpa [abs_of_nonneg ht] using he'⟩
      · right
        change slabEnergy K R i (-((a i)^2)) δ w = _
        rw [slabEnergy, Set.indicator_of_mem]
        refine ⟨wr',?_⟩
        rw [← abs_neg, neg_sub', sub_neg_eq_add]
        simpa [sub_eq_add_neg, abs_of_neg (not_le.mp ht)] using he'
    have cheap (b : Bool) : bank (i,some b) w ≪[D] 1 := by
      price [hpays (i,some b), hu, hj, hb, hc]
    scale_lp [alt, cheap true, cheap false, hp, hd]
  let i : H := Classical.ofNonempty
  price [heavy i,ac i,hc,fine (a,w) hz ac clear]

/-! ## Movement at the smoothing scale -/

def Above (b : ℝ) (u : Param H ι) := ∀ i, b ≤ u.1 i

omit [Nonempty H]
variable {K : Fam (Rows H ι)} {δ : Fam ℝ} {R : ℝ} {u v : Fam (Param H ι)}

lemma fst_le (u : Param H ι) (i : H) : |u.1 i| ≤ ‖u‖ :=
  (norm_le_pi_norm u.1 i).trans (le_max_left ..)

lemma fst_sub_le (u v : Param H ι) (i : H) : |u.1 i - v.1 i| ≤ dist u v := by
  rw [dist_eq_norm]
  exact fst_le (u-v) i

lemma above_of_comparable (hd : δ ≪≪[D] 1)
    (hz : Ev (Zone K R u)) (hu : ∀ i : H, u.1 i ≍[D] 1) :
    Ev (Above δ u) := by
  refine ev_forall_static.mpr fun i => ?_
  price [hu i,hd, show Ev (0 < u.1 i) from hz.mono fun _ ht => (ht.2 i).1]

lemma move_above (hp : Ev (0 < δ)) (hd : δ ≪≪[base] 1) (c : ℝ)
    (ha : Ev (Above ((c+1)*δ) u)) (hv : Ev (dist u v ≤ δ^4)) :
    Ev (Above (c*δ) v) := by
  refine ev_forall_static.mpr fun i => ?_
  have hh : Ev (δ^4 ≤ δ) := by price [hp,hd]
  scale_lp [hv, hh, always (fst_sub_le u v i), ev_forall_static.mp ha i]

lemma move_norm (hd : δ ≪≪[base] 1) (hR : Ev (‖u‖ ≤ R)) (hv : Ev (dist u v ≤ δ^4)) :
    Ev (‖v‖ ≤ R+1) := by
  scale_lp [always (abs_norm_sub_norm_le u v), hv, hR, hd,
    always (dist_eq_norm u v)]

def margin (K : Rows H ι) (u : Param H ι) (i : H) :=
  |K u.2 i| - (u.1 i)^2

lemma Frame.move_margin (h : Frame K) (hp : Ev (0 < δ)) (hd : δ ≪≪[base] 1)
    (hR : Ev (‖u‖ ≤ R)) (hv : Ev (dist u v ≤ δ^4)) :
    Ev (∀ i, |margin K u i - margin K v i| < δ^2) := by
  refine ev_forall_static.mpr fun i => ?_
  have hw : Ev (dist u.2 v.2 ≤ δ^4) :=
    hv.mono fun _ ht => (le_max_right ..).trans ht
  have row : |K u.2 i| - |K v.2 i| ≪[base] δ^4 := by
    price [always (abs_abs_sub_abs_le_abs_sub (K u.2 i) (K v.2 i)), h.disp i u.2 v.2, hw,
      always (dist_nonneg (x := u.2) (y := v.2))]
  have col : (u.1 i)^2 - (v.1 i)^2 ≪[base] δ^4 := by
    simp only [sq_sub_sq]
    price [always (fst_le u i), hR, always (fst_le v i), move_norm hd hR hv,
      always (fst_sub_le u v i), hv]
  price [row,col,hp,hd,
    always (sub_sub_sub_comm (|K u.2 i|) ((u.1 i)^2) (|K v.2 i|) ((v.1 i)^2))] unfold [margin]

lemma Frame.move_zone (h : Frame K) (hp : Ev (0 < δ)) (hd : δ ≪≪[base] 1)
    (hR : Ev (‖u‖ ≤ R)) (hc : Ev (Cell K u)) (ha : Ev (Above (2*δ) u))
    (hv : Ev (dist u v ≤ δ^4)) :
    Ev (Zone K (R+1) v) ∧ Ev (Above δ v) := by
  have above : Ev (Above δ v) := by
    simpa using move_above hp hd 1 (by norm_num; exact ha) hv
  refine ⟨?_,above⟩
  filter_upwards [move_norm hd hR hv, hc, above, hp,
    h.move_margin hp hd hR hv] with _ hr hc' ha' hp' hm
  refine ⟨hr, fun i => ⟨hp'.trans_le (ha' i), ?_⟩⟩
  have hh := abs_lt.mp (hm i)
  unfold margin at hh
  linarith [(hc' i).2, pow_le_pow_left₀ hp'.le (ha' i) 2]

lemma Frame.move_cell (h : Frame K) (hp : Ev (0 < δ)) (hd : δ ≪≪[D] 1)
    (hz : Ev (Zone K R u)) (hu : ∀ i : H, u.1 i ≍[D] 1)
    (hc : Ev (Clear K δ u)) (hv : Ev (dist u v ≤ δ^4)) :
    Ev (Above (2*δ) v) ∧ Ev (Cell K u ↔ Cell K v) := by
  have ha := move_above hp hd.base 2 (above_of_comparable (by price [hd]) hz hu) hv
  refine ⟨ha,?_⟩
  have hm := h.move_margin hp hd.base (hz.mono fun _ ht => ht.1) hv
  have hh : Ev (δ^2 ≤ δ) := by price [hp,hd]
  filter_upwards [hz,ha,hp,hm,hc,hh] with _ hz' ha' hp' hm' hc' hh'
  refine forall_congr' fun i => ?_
  have pos : 0 < v.1 i := (by positivity : 0 < 2*δ).trans_le (ha' i)
  simp only [(hz'.2 i).1,pos,true_and]
  have mm := abs_lt.mp (hm' i)
  unfold margin at mm
  rcases lt_abs.mp (hc' i) with h₁|h₂ <;> constructor <;> intro <;> linarith

end Tray
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair
