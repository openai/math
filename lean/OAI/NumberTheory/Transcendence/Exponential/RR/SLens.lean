module

public import OAI.NumberTheory.Transcendence.Curves.Localization.Geometry
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Fixed charts in inverted coordinates

For the sensitivity estimate we work in a bounded region in inverted
coordinates. The punctures are all well inside the unit disk in these
coordinates; we cover by exponential charts. These give logarithmic
coordinates near cusps; for simplicity we use the same kind of chart
for ordinary points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Filter Metric Curves Kernel
open Real (exp)
open scoped Topology

variable {A : Finset ℂ}

/-- Inversion: the original center goes to infinity; all punctures
(including the old point at infinity) land near zero. -/
structure Lens (x : U A) where
  r : ℝ
  pos : 0 < r
  le_one : r ≤ 1
  far : ∀ a ∈ A, 100 * r ≤ dist a x

namespace Lens

lemma nonempty (x : U A) : Nonempty (Lens x) := by
  obtain ⟨R, hR, hx⟩ := ((eventually_ge_atTop 1).and (eventually_inCore x)).exists
  have hp := one_pos.trans_le hR
  have : 1/R ≤ 1 := by rwa [div_le_one hp]
  exact ⟨⟨1/R/100, by positivity, by linarith, fun a ha => by
    rw [dist_comm]; linarith [hx.le_dist ha]⟩⟩

variable {x : U A} (l : Lens x)

def z (w : ℂ) : ℂ := x + l.r / w

def inv (z : ℂ) : ℂ := l.r / (z - x)

open Classical in
def poles : Finset ℂ := insert 0 (A.image l.inv)

lemma zero_mem : 0 ∈ l.poles := by simp [poles]

lemma inv_mem {a : ℂ} (ha : a ∈ A) : l.inv a ∈ l.poles := by
  simp only [poles, Finset.mem_insert, Finset.mem_image]
  exact Or.inr ⟨a, ha, rfl⟩

lemma rad_ne : (l.r : ℂ) ≠ 0 := by exact_mod_cast l.pos.ne'

lemma norm_rad : ‖(l.r : ℂ)‖ = l.r := by simp [l.pos.le]

lemma norm_inv (v : ℂ) : ‖l.inv v‖ = l.r / dist v x := by
  rw [inv, norm_div, l.norm_rad, dist_eq_norm]

lemma pole_small {a : ℂ} (ha : a ∈ l.poles) : ‖a‖ ≤ 1/100 := by
  simp only [poles, Finset.mem_insert, Finset.mem_image] at ha
  rcases ha with rfl|⟨b,hb,rfl⟩
  · norm_num
  rw [norm_inv, div_le_iff₀ (by linarith [l.pos, l.far b hb])]
  linarith [l.far b hb]

lemma inv_z (w : ℂ) : l.inv (l.z w) = w := by
  rw [inv, z, add_sub_cancel_left, div_div_cancel₀ l.rad_ne]

lemma z_inv (v : ℂ) : l.z (l.inv v) = v := by
  rw [z, inv, div_div_cancel₀ l.rad_ne, add_sub_cancel]

lemma dist_z (w : ℂ) : dist (l.z w) x = l.r / ‖w‖ := by
  rw [z, dist_eq_norm, add_sub_cancel_left, norm_div, l.norm_rad]

lemma mem {w : ℂ} (h : w ∉ l.poles) : l.z w ∈ U A :=
  fun ha => h (l.inv_z w ▸ l.inv_mem ha)

lemma free : closedBall (x:ℂ) (16*l.r) ⊆ U A := by
  intro a ha hn
  linarith [mem_closedBall.mp ha, l.far a hn, l.pos]

variable {w v : ℂ}

lemma dist_pair (hw : w ≠ 0) (hv : v ≠ 0) :
    dist (l.z w) (l.z v) = l.r * dist w v / (‖w‖ * ‖v‖) := by
  have : l.z w - l.z v = l.r * (v - w) / (w * v) := by
    unfold z
    field_simp
    ring
  rw [dist_eq_norm, this, norm_div, norm_mul, norm_mul, l.norm_rad,
    dist_comm, dist_eq_norm]

lemma inv_ne {a : ℂ} (ha : a ∈ A) : l.inv a ≠ 0 :=
  div_ne_zero l.rad_ne (sub_ne_zero.mpr (fun h => x.prop (h ▸ ha)))

lemma half_dist (hw : w ≠ 0) (hv : v ≠ 0)
    (hd : ∀ b ∈ l.poles, 10 * dist w v ≤ dist w b) {a : ℂ} (ha : a ∈ A) :
    dist (l.z w) (l.z v) ≤ dist (l.z w) a / 2 := by
  rw [← l.z_inv a, l.dist_pair hw hv, l.dist_pair hw (l.inv_ne ha)]
  have hr := l.pos
  have := l.inv_ne ha
  field_simp
  have hw' : 10 * dist w v ≤ ‖w‖ := by simpa using hd _ l.zero_mem
  have hv' : 9 * dist w v ≤ ‖v‖ := by linarith [norm_sub_norm_le w v, dist_eq_norm w v]
  have hb : ‖l.inv a‖ ≤ dist w (l.inv a) + dist w v + ‖v‖ := by
    simpa [dist_comm] using dist_triangle4 (l.inv a) w v 0
  nlinarith [hd _ (l.inv_mem ha), dist_nonneg (x := w) (y := v)]

lemma core_estimate {T K : ℝ} (hT : 0 ≤ T)
    (hr : exp (-K) ≤ l.r) (hx : ‖(x:ℂ)‖ + 1 ≤ exp K)
    (hd : ∀ b ∈ l.poles, exp (-T) ≤ dist w b) (hw : ‖w‖ ≤ 1)
    (y : U A) (hy : (y:ℂ) = l.z w) :
    InCore (exp (K+T)) y := by
  have h0 : exp (-T) ≤ ‖w‖ := by simpa using hd _ l.zero_mem
  have h0' := (Real.exp_pos _).trans_le h0
  have hd' : dist (y:ℂ) x ≤ exp T := by
    rw [hy, l.dist_z, div_le_iff₀ h0']
    exact l.le_one.trans (by
      simpa [← Real.exp_add] using mul_le_mul_of_nonneg_left h0 (Real.exp_pos T).le)
  constructor
  · rw [Real.exp_add]
    rw [dist_eq_norm] at hd'
    nlinarith [Real.one_le_exp hT, norm_sub_norm_le (y:ℂ) x, norm_nonneg (x:ℂ)]
  · intro a ha
    rw [hy, ← l.z_inv a, l.dist_pair (norm_pos_iff.mp h0') (l.inv_ne ha)]
    apply le_trans (b := l.r * dist w (l.inv a))
    · rw [one_div, ← Real.exp_neg, neg_add, Real.exp_add]
      exact mul_le_mul hr (hd _ (l.inv_mem ha)) (by positivity) l.pos.le
    exact le_div_self (mul_nonneg l.pos.le dist_nonneg)
      (mul_pos h0' (norm_pos_iff.mpr (l.inv_ne ha)))
      ((mul_le_of_le_one_left (norm_nonneg _) hw).trans (by linarith [l.pole_small (l.inv_mem ha)]))

/-- A log chart of the lens. The right half plane (`u.re ≥ 0`) is safe. -/
structure Chart where
  center : ℂ
  fee : ℝ
  large : 100 ≤ fee
  small : ‖center‖ ≤ 3/5
  far : ∀ a ∈ l.poles, center ≠ a → 3 * exp (-fee) ≤ dist center a

namespace Chart

variable {l} (c : l.Chart) {u : ℂ}

def map (u : ℂ) := c.center + Complex.exp (-c.fee-u)

lemma analytic (u) : AnalyticAt ℂ c.map u :=
  analyticAt_const.add ((analyticAt_const.sub analyticAt_id).cexp)

lemma dist_map (u) :
    dist (c.map u) c.center = exp (-(c.fee+u.re)) := by
  rw [map, dist_eq_norm, add_sub_cancel_left, Complex.norm_exp, Complex.sub_re,
    Complex.neg_re, Complex.ofReal_re, neg_add, sub_eq_add_neg]

lemma bound : exp (-c.fee) ≤ 1/100 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp c.fee, c.large])

lemma dist_le (hu : 0 ≤ u.re) : dist (c.map u) c.center ≤ exp (-c.fee) := by
  rw [dist_map, Real.exp_le_exp]; linarith

lemma away' (hu : 0 ≤ u.re) {a} (ha : a ∈ l.poles) (hne : c.center ≠ a) :
    exp (-c.fee) ≤ dist (c.map u) a := by
  linarith [c.dist_le hu, c.far _ ha hne, dist_triangle c.center (c.map u) a,
    dist_comm (c.map u) c.center, Real.exp_pos (-c.fee)]

lemma away (hu : 0 ≤ u.re) (a) (ha : a ∈ l.poles) :
    exp (-(c.fee+u.re)) ≤ dist (c.map u) a := by
  rw [← c.dist_map]
  by_cases he : c.center = a
  · exact he ▸ le_rfl
  exact (c.dist_le hu).trans (c.away' hu ha he)

lemma safe (hu : 0 ≤ u.re) : c.map u ∉ l.poles := by
  intro h
  simpa using (Real.exp_pos _).trans_le (c.away hu _ h)

lemma ne (hu : 0 ≤ u.re) : c.map u ≠ 0 := fun h => c.safe hu (h ▸ l.zero_mem)

lemma norm (hu : 0 ≤ u.re) : ‖c.map u‖ ≤ 3/4 := by
  have h := (c.dist_le hu).trans c.bound
  rw [dist_eq_norm] at h
  linarith [norm_sub_norm_le (c.map u) c.center, c.small]

lemma slide (u h : ℂ) :
    c.map (u+h) = c.center + (c.map u - c.center) * Complex.exp (-h) := by
  rw [map, map, add_sub_cancel_left, ← Complex.exp_add, sub_add_eq_sub_sub,
    ← sub_eq_add_neg]

lemma pair (u v) :
    dist (c.map u) (c.map v) =
      exp (-(c.fee+u.re)) * ‖Complex.exp (u-v) - 1‖ := by
  rw [← c.dist_map, dist_comm, dist_eq_norm, dist_eq_norm, ← norm_mul]
  have he := c.slide u (v-u)
  rw [add_sub_cancel, neg_sub] at he
  rw [he]; congr 1; ring

lemma close (hu : 0 ≤ u.re) (hd : dist u v ≤ 1/100) (a) (ha : a ∈ l.poles) :
    10 * dist (c.map u) (c.map v) ≤ dist (c.map u) a := by
  apply le_trans _ (c.away hu a ha)
  rw [pair, mul_left_comm]
  apply mul_le_of_le_one_right (by positivity)
  rw [dist_eq_norm] at hd
  linarith [Complex.norm_exp_sub_one_le (x := u-v) (by linarith)]

lemma separated (hd : dist u v = 1/4) :
    exp (-(c.fee+u.re)) * (1/8) ≤ dist (c.map u) (c.map v) := by
  rw [pair]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [dist_eq_norm] at hd
  have he := Complex.norm_exp_sub_one_sub_id_le (x := u-v) (by linarith)
  rw [hd, norm_sub_rev] at he
  linarith [norm_sub_norm_le (u-v) (Complex.exp (u-v)-1)]

structure Window (u : ℂ) : Prop where
  re : 100 ≤ u.re
  im : |u.im| ≤ 8
  cap : c.center ∉ l.poles → u.re ≤ 200

lemma Window.nonneg {c : l.Chart} (hu : c.Window u) : 0 ≤ u.re :=
  le_trans (by norm_num) hu.re

def Houses (w : ℂ) :=
  ∃ u, c.map u = w ∧ ∀ v ∈ closedBall u (1/4), c.Window v

lemma houses (hs : dist w c.center ≤ exp (-(c.fee+110)))
    (hne : w ≠ c.center)
    (hcap : c.center ∉ l.poles → exp (-(c.fee+190)) ≤ dist w c.center) :
    c.Houses w := by
  let u := -(c.fee:ℂ) - Complex.log (w-c.center)
  refine ⟨u, ?_, fun v hv => ?_⟩
  · rw [map, show -(c.fee:ℂ) - u = _ from sub_sub_cancel ..,
      Complex.exp_log (sub_ne_zero.mpr hne), add_sub_cancel]
  have hr : u.re = -c.fee - Real.log (dist w c.center) := by simp [u, dist_eq_norm, Complex.log_re]
  have hi : |u.im| ≤ 4 := by
    simpa [u, Complex.log_im] using (Complex.abs_arg_le_pi (w-c.center)).trans Real.pi_le_four
  rw [← Real.log_le_iff_le_exp (dist_pos.mpr hne)] at hs
  rw [mem_closedBall, dist_eq_norm] at hv
  have hd := abs_le.mp (Complex.abs_re_le_norm (v-u))
  rw [Complex.sub_re] at hd
  refine ⟨by linarith, ?_, fun h => ?_⟩
  · have := Complex.abs_im_le_norm (v-u)
    rw [Complex.sub_im] at this
    linarith [abs_sub_abs_le_abs_sub v.im u.im]
  · linarith [(Real.le_log_iff_exp_le (dist_pos.mpr hne)).mpr (hcap h)]

end Chart

private lemma local_houses (w : ℂ) (hw : ‖w‖ ≤ 1/2) :
    ∃ c : l.Chart, ∀ᶠ v in 𝓝 w, v ∉ l.poles → c.Houses v := by
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero
  have hf : ∀ᶠ f : ℝ in atTop, ∀ a ∈ l.poles, w ≠ a → exp (-f) ≤ dist w a / 4 :=
    (eventually_all_finset l.poles).mpr fun a _ => by
      by_cases h : w = a
      · simp [h]
      filter_upwards [ht.eventually (ge_mem_nhds (div_pos (dist_pos.mpr h) (by norm_num : (0:ℝ) < 4)))]
        with _ hh _
      exact hh
  obtain ⟨f,hl,he,hf⟩ := ((eventually_ge_atTop 100).and
    ((ht.eventually (ge_mem_nhds (show (0:ℝ) < 1/10 by norm_num))).and hf)).exists
  change exp (-f) ≤ 1/10 at he
  by_cases hp : w ∈ l.poles
  · let c : l.Chart := ⟨w, f, hl, by linarith,
      fun a ha h => by linarith [hf a ha h, Real.exp_pos (-f)]⟩
    refine ⟨c, ?_⟩
    filter_upwards [closedBall_mem_nhds w (Real.exp_pos (-(f+110)))] with v hv h
    exact c.houses hv (fun he => h (he ▸ hp)) (fun h => (h hp).elim)
  · let b : ℂ := w - exp (-(f+150))
    have hd : dist w b = exp (-(f+150)) := by
      unfold b
      rw [dist_eq_norm, sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hd' : dist w b ≤ exp (-f) := by rw [hd, Real.exp_le_exp]; linarith
    let c : l.Chart := ⟨b, f, hl,
      by linarith [dist_comm w b, dist_eq_norm b w, norm_sub_norm_le b w],
      fun a ha _ => by linarith [dist_triangle w b a, hf a ha (fun h => hp (h ▸ ha))]⟩
    refine ⟨c, ?_⟩
    have hc : ContinuousAt (fun v => dist v b) w := by fun_prop
    filter_upwards [hc (Icc_mem_nhds (a := exp (-(f+190))) (b := exp (-(f+110)))
      (by simp only [hd, Real.exp_lt_exp]; linarith)
      (by simp only [hd, Real.exp_lt_exp]; linarith))] with v hv _
    exact c.houses hv.2 (dist_pos.mp ((Real.exp_pos _).trans_le hv.1)) (fun _ => hv.1)

def Covers (s : Finset l.Chart) : Prop :=
  ∀ w : ℂ, ‖w‖ ≤ 1/2 → w ∉ l.poles → ∃ c ∈ s, c.Houses w

lemma exists_cover : ∃ s, l.Covers s := by
  let S (c : l.Chart) := {w | w ∉ l.poles → c.Houses w}
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0:ℂ) (1/2)).elim_finite_subcover
    (fun c => interior (S c)) (fun _ => isOpen_interior) (by
      intro w hw
      obtain ⟨c,h⟩ := l.local_houses w (by simpa using hw)
      exact Set.mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr h⟩)
  refine ⟨s, fun w hw hp => ?_⟩
  obtain ⟨c,hc,h⟩ := Set.mem_iUnion₂.mp (hs (show w ∈ _ by simpa using hw))
  exact ⟨c,hc,interior_subset h hp⟩

end Lens
end OAI.NumberTheory.Transcendence.Exponential.RR.S
