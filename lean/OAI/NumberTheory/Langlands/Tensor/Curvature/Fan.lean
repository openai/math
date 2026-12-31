module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Sectors in a tangent fan. Squared distance recurrence and CAT(0).
-/

noncomputable section

@[expose] public section

/-! ## Elementary Busemann geometry -/

namespace OAI.NumberTheory.Langlands.Tensor.Curvature

open Set

variable {X : Type} [MetricSpace X]

/-- Point on segment, with weight t on the second endpoint. -/
structure On (x y : X) (t : ℝ) (z : X) : Prop where
  mem : t ∈ Icc (0 : ℝ) 1
  left : dist x z = t * dist x y
  right : dist z y = (1-t) * dist x y

/-- Geodesic metric space, with jointly convex distance. -/
structure Busemann (X : Type) [MetricSpace X] : Prop where
  segment (x y : X) {t : ℝ} : t ∈ Icc (0 : ℝ) 1 → ∃ z, On x y t z
  convex {x y z x' y' z' : X} {t : ℝ} : On x y t z → On x' y' t z' →
    dist z z' ≤ (1-t)*dist x x' + t*dist y y'

variable {x y z : X} {s t : ℝ}

theorem On.of_le (ht : t ∈ Icc (0 : ℝ) 1)
    (hl : dist x z ≤ t * dist x y)
    (hr : dist z y ≤ (1-t) * dist x y) : On x y t z := by
  refine ⟨ht,?_,?_⟩ <;> linarith [dist_triangle x z y]

theorem on_zero (x y : X) : On x y 0 x := ⟨by simp, by simp, by simp⟩

theorem on_one (x y : X) : On x y 1 y := ⟨by simp, by simp, by simp⟩

theorem On.compose {w : X} (hz : On x y t z) (hw : On x z s w) :
    On x y (s*t) w := by
  apply of_le
  · exact ⟨mul_nonneg hw.mem.1 hz.mem.1,
      (mul_le_of_le_one_left hz.mem.1 hw.mem.2).trans hz.mem.2⟩
  · rw [hw.left, hz.left, mul_assoc]
  · refine (dist_triangle w z y).trans ?_
    rw [hw.right, hz.left, hz.right]
    exact le_of_eq (by ring)

namespace Busemann

variable (h : Busemann X)

include h

theorem unique {w} (hz : On x y t z) (hw : On x y t w) : z = w :=
  dist_eq_zero.mp (le_antisymm (by simpa using h.convex hz hw) dist_nonneg)

open Classical in
/-- Point on the segment, or x outside the parameter interval. -/
def point (h : Busemann X) (x y : X) (t : ℝ) : X :=
  if ht : t ∈ Icc (0 : ℝ) 1 then (h.segment x y ht).choose else x

theorem on_point (x y) (ht : t ∈ Icc (0 : ℝ) 1) : On x y t (h.point x y t) := by
  rw [point, dite_eq_left ht]
  exact (h.segment x y ht).choose_spec

theorem point_zero (x y) : h.point x y 0 = x :=
  h.unique (h.on_point _ _ (by simp)) (on_zero x y)

theorem point_one (x y) : h.point x y 1 = y :=
  h.unique (h.on_point _ _ (by simp)) (on_one x y)

/-- Compatibility with rescaling. -/
theorem point_inner (x y) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    On x (h.point x y t) s (h.point x y (s*t)) := by
  have k := h.on_point x (h.point x y t) hs
  have c := (h.on_point x y ht).compose k
  rwa [h.unique (h.on_point x y c.mem) c]

theorem dist_points (x y) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (h.point x y s) (h.point x y t) = |t-s| * dist x y := by
  wlog st : s ≤ t generalizing s t
  · rw [dist_comm, this ht hs (le_of_not_ge st), abs_sub_comm]
  rcases st.eq_or_lt with rfl|hst
  · simp
  have tp : 0 < t := lt_of_le_of_lt hs.1 hst
  have k := h.point_inner x y ht
    (show s/t ∈ Icc (0 : ℝ) 1 from ⟨div_nonneg hs.1 ht.1, (div_le_one tp).mpr st⟩)
  rw [div_mul_cancel₀ _ tp.ne'] at k
  rw [k.right, (h.on_point x y ht).left, abs_of_nonneg (sub_nonneg.mpr st),
    ← mul_assoc, sub_mul, div_mul_cancel₀ _ tp.ne', one_mul]

end Busemann

end OAI.NumberTheory.Langlands.Tensor.Curvature

/-! ## The fan of tangent rays -/

namespace OAI.NumberTheory.Langlands.Tensor.Curvature

open Set Filter Topology

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {h : Busemann X} {o : X} {f : X → ℝ → Y} {s t : ℝ}

/-- Tangent rays at o, indexed by points of X. -/
def Fan (h : Busemann X) (o : X) (f : X → ℝ → Y) : Prop :=
  ∀ (x y) {s t : ℝ}, 0 ≤ s → 0 ≤ t →
    Tendsto (fun r : ℝ => r * dist (h.point o x (s/r)) (h.point o y (t/r)))
      atTop (𝓝 (dist (f x s) (f y t)))

private theorem seg {r} (hs : 0 ≤ s) (hr : 0 < r) (hle : s ≤ r) :
    s/r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs hr.le, (div_le_one hr).mpr hle⟩

/-- The needed limits always exist by convexity. -/
theorem Busemann.tangent_dist (h : Busemann X) (o x y : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∃ d : ℝ, Tendsto (fun r : ℝ => r * dist (h.point o x (s/r)) (h.point o y (t/r)))
      atTop (𝓝 d) := by
  let a (r) := r * dist (h.point o x (s/r)) (h.point o y (t/r))
  have mono (r u) (hr : 0 < r) (sr : s ≤ r) (tr : t ≤ r) (ru : r ≤ u) :
      a u ≤ a r := by
    have hu := hr.trans_le ru
    have b := seg hr.le hu ru
    have le := h.convex (h.point_inner o x (seg hs hr sr) b)
      (h.point_inner o y (seg ht hr tr) b)
    have e (z) : r/u * (z/r) = z/u := by field_simp
    rw [dist_self, mul_zero, zero_add, e, e] at le
    exact (mul_le_mul_of_nonneg_left le hu.le).trans_eq (by
      rw [← mul_assoc, mul_div_cancel₀ _ hu.ne'])
  let R := max 1 (max s t)
  have pos (r) : 0 < max R r := lt_of_lt_of_le zero_lt_one
    ((le_max_left ..).trans (le_max_left ..))
  have ma : Antitone (fun r => a (max R r)) := by
    intro r u ru
    have m : max s t ≤ max R r := (le_max_right ..).trans (le_max_left ..)
    exact mono _ _ (pos r) ((le_max_left ..).trans m) ((le_max_right ..).trans m)
      (max_le_max le_rfl ru)
  have lim := tendsto_atTop_ciInf ma ⟨0,by
    rintro _ ⟨r,rfl⟩; exact mul_nonneg (pos r).le dist_nonneg⟩
  refine ⟨_,lim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  rw [max_eq_right hr]

namespace Fan

variable (hf : Fan h o f)

include hf

theorem zero (x y : X) : f x 0 = f y 0 := by
  have := hf x y (le_refl 0) (le_refl 0)
  simp only [zero_div, h.point_zero, dist_self, mul_zero] at this
  exact dist_eq_zero.mp (tendsto_nhds_unique this tendsto_const_nhds)

theorem ray (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (f x s) (f x t) = |t-s| * dist o x := by
  refine tendsto_nhds_unique (hf x x hs ht) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop s, eventually_ge_atTop t]
    with r hr sr tr
  rw [h.dist_points o x (seg hs hr sr) (seg ht hr tr), ← sub_div,
    abs_div, abs_of_pos hr, ← mul_assoc r, mul_div_cancel₀ _ hr.ne']

theorem homogeneous (x y : X) (ht : 0 ≤ t) :
    dist (f x t) (f y t) = t * dist (f x 1) (f y 1) := by
  rcases ht.eq_or_lt with rfl|tp
  · rw [hf.zero x y, dist_self, zero_mul]
  refine tendsto_nhds_unique (hf x y ht ht) ?_
  have rlim : Tendsto (fun r : ℝ => r/t) atTop atTop :=
    tendsto_id.atTop_div_const tp
  refine (((hf x y zero_le_one zero_le_one).comp rlim).const_mul t).congr (fun r => ?_)
  simp only [Function.comp_apply, one_div, inv_div, ← mul_assoc, mul_div_cancel₀ _ tp.ne']

theorem dist_le (x y : X) :
    dist (f x 1) (f y 1) ≤ dist x y := by
  apply le_of_tendsto (hf x y zero_le_one zero_le_one)
  filter_upwards [eventually_ge_atTop 1] with r hr
  have rp := zero_lt_one.trans_le hr
  have t := seg zero_le_one rp hr
  refine (mul_le_mul_of_nonneg_left
    (h.convex (h.on_point o x t) (h.on_point o y t)) rp.le).trans ?_
  rw [dist_self, mul_zero, zero_add, ← mul_assoc, mul_div_cancel₀ _ rp.ne', one_mul]

theorem opposite (x y : X) (he : dist o x + dist o y = dist x y)
    (ht : 0 ≤ t) :
    dist (f x t) (f y t) = t * dist x y := by
  rw [hf.homogeneous x y ht]
  congr 1
  apply le_antisymm (hf.dist_le x y)
  apply ge_of_tendsto (hf x y zero_le_one zero_le_one)
  filter_upwards [eventually_ge_atTop 1] with r hr
  have rp := zero_lt_one.trans_le hr
  rw [← div_le_iff₀' rp]
  have b := seg zero_le_one rp hr
  have tri := dist_triangle4 x (h.point o x (1/r)) (h.point o y (1/r)) y
  rw [dist_comm x (h.point ..), (h.on_point o x b).right,
    (h.on_point o y b).right] at tri
  rw [← he] at tri ⊢
  simp only [div_eq_mul_inv] at tri ⊢
  linarith only [tri]

/-- Rays preserve affine interpolation. -/
theorem on_ray (x : X) (hs : 0 ≤ s) (ht : 0 ≤ t) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    On (f x s) (f x t) b (f x ((1-b)*s + b*t)) := by
  have h' := sub_nonneg.mpr hb.2
  have c := add_nonneg (mul_nonneg h' hs) (mul_nonneg hb.1 ht)
  refine ⟨hb,?_,?_⟩
  · rw [hf.ray x hs ht, hf.ray x hs c,
      show (1-b)*s + b*t - s = b*(t-s) by ring, abs_mul, abs_of_nonneg hb.1, mul_assoc]
  · rw [hf.ray x hs ht, hf.ray x c ht,
      show t - ((1-b)*s + b*t) = (1-b)*(t-s) by ring,
      abs_mul, abs_of_nonneg h', mul_assoc]

end Fan
end OAI.NumberTheory.Langlands.Tensor.Curvature

/-! ## Affine sectors have a speed seminorm -/

namespace OAI.NumberTheory.Langlands.Tensor.Curvature

open Set

abbrev Coord := ℝ × ℝ

variable {X : Type} [MetricSpace X] {F : Coord → X} {x y : Coord} {t : ℝ}

def Sector (F : Coord → X) : Prop :=
  ∀ {x y : Coord}, 0 ≤ x → 0 ≤ y → ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    On (F x) (F y) t (F ((1-t) • x + t • y))

def speed (F : Coord → X) (v : Coord) : ℝ :=
  dist (F v⁺) (F v⁻)

theorem nn_scale (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ t • x :=
  ⟨mul_nonneg ht hx.1, mul_nonneg ht hx.2⟩

theorem nn_mix (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (1-t) • x + t • y :=
  add_nonneg (nn_scale hx (sub_nonneg.mpr ht.2)) (nn_scale hy ht.1)

theorem speed_neg (F : Coord → X) (v : Coord) :
    speed F (-v) = speed F v := by
  simp only [speed, posPart_neg, negPart_neg]
  exact dist_comm ..

namespace Sector

variable (h : Sector F) (hb : Busemann X)

include h hb

open Filter Topology in
/-- Opposite edges have equal length. Contract CD toward A by a small
positive factor t. This measures the speed on an interior edge close
to AB. By Busemann convexity it is at most the speed on CD. -/
theorem parallel_le {a b c d : Coord}
    (ha : 0 ≤ a) (hb' : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : a-b = c-d) :
    dist (F a) (F b) ≤ dist (F c) (F d) := by
  let r (t : ℝ) :=
    t * dist (F a) (F c) + dist (F c) (F d) + t * dist (F b) (F d)
  have cont : Continuous r := by unfold r; fun_prop
  rw [show dist (F c) (F d) = r 0 by simp [r]]
  apply ge_of_tendsto ((cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht'
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht'.1.le, ht'.2⟩
  let x := (1-t) • a + t • c
  let y := (1-t) • b + t • d
  have eq : (1-t) • x + t • y = (1-t) • a + t • d := by
    have : a = c-d+b := (sub_eq_iff_eq_add).mp he
    unfold x y
    rw [this]
    module
  have k := hb.convex (h ha hc ht) (h ha hd ht)
  rw [dist_self, mul_zero, zero_add, ← eq,
    (h (nn_mix ha hc ht) (nn_mix hb' hd ht) ht).left] at k
  refine (dist_triangle4 (F a) (F x) (F y) (F b)).trans ?_
  rw [(h ha hc ht).left, dist_comm (F y), (h hb' hd ht).left]
  exact add_le_add (add_le_add le_rfl (le_of_mul_le_mul_left k ht'.1)) le_rfl

theorem dist_eq (hx : 0 ≤ x) (hy : 0 ≤ y) :
    dist (F x) (F y) = speed F (x-y) :=
  le_antisymm
    (parallel_le h hb hx hy (posPart_nonneg _) (negPart_nonneg _)
      (posPart_sub_negPart _).symm)
    (parallel_le h hb (posPart_nonneg _) (negPart_nonneg _) hx hy
      (posPart_sub_negPart _))

theorem speed_small (ht : t ∈ Icc (0 : ℝ) 1) (v : Coord) :
    speed F (t • v) = t * speed F v := by
  have hp := posPart_nonneg v
  have hn := negPart_nonneg v
  have k := (h hp hn ht).left
  rw [dist_eq h hb hp (nn_mix hp hn ht),
    show v⁺ - ((1-t) • v⁺ + t • v⁻) = t • v by
      calc
        _ = t • (v⁺ - v⁻) := by module
        _ = _ := by rw [posPart_sub_negPart]] at k
  exact k

theorem speed_nn (ht : 0 ≤ t) (v : Coord) : speed F (t • v) = t * speed F v := by
  rcases le_total t 1 with hl|hl
  · exact speed_small h hb ⟨ht,hl⟩ v
  · have tn := (zero_lt_one.trans_le hl).ne'
    have k := speed_small h hb ⟨inv_nonneg.mpr ht, inv_le_one_of_one_le₀ hl⟩ (t • v)
    rw [inv_smul_smul₀ tn] at k
    rw [k, mul_inv_cancel_left₀ tn]

theorem speed_smul (t : ℝ) (v : Coord) : speed F (t • v) = |t| * speed F v := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht, speed_nn h hb ht]
  · rw [abs_of_nonpos ht, ← speed_nn h hb (neg_nonneg.mpr ht), neg_smul, speed_neg]

open Filter Topology in
/-- The speed plane can be realized as a blowup limit within the sector. -/
theorem blowup :
    ∃ g : ℝ → Coord → X, ∀ x y, Tendsto (fun r => r * dist (g r x) (g r y))
      atTop (𝓝 (speed F (x-y))) := by
  let place (r : ℝ) (x : Coord) := r⁻¹ • (x + (r,r))
  have pos (x) : ∀ᶠ r in atTop, 0 ≤ place r x := by
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-x.1),
      eventually_ge_atTop (-x.2)] with r hr h₁ h₂
    exact nn_scale ⟨neg_le_iff_add_nonneg'.mp h₁, neg_le_iff_add_nonneg'.mp h₂⟩
      (inv_nonneg.mpr hr)
  refine ⟨fun r x => F (place r x), fun x y => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0, pos x, pos y] with r hr hx hy
  rw [dist_eq h hb hx hy]
  unfold place
  rw [← smul_sub, add_sub_add_right_eq_sub, speed_nn h hb (inv_nonneg.mpr hr.le),
    mul_inv_cancel_left₀ hr.ne']

end Sector

/-- Sector speeds are Euclidean (possibly with kernel). -/
def Rigid (X : Type) [MetricSpace X] : Prop :=
  ∀ (F : Coord → X), Sector F → ∀ x y,
    speed F (x+y) ^ 2 + speed F (x-y) ^ 2 =
      2 * speed F x ^ 2 + 2 * speed F y ^ 2

end OAI.NumberTheory.Langlands.Tensor.Curvature

/-! ## CAT(0) from rigidity -/

namespace OAI.NumberTheory.Langlands.Tensor.Curvature

open Set

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]
variable {h : Busemann X} {o : X} {f : X → ℝ → Y}

private theorem ratio {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let t := b / (a+b)
    t ∈ Icc (0 : ℝ) 1 ∧ t * (a+b) = b ∧ (1-t) * (a+b) = a := by
  rcases (add_nonneg ha hb).eq_or_lt with eq|lt
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst a b
    simp
  refine ⟨⟨div_nonneg hb lt.le, (div_le_one lt).mpr (by linarith)⟩,
    div_mul_cancel₀ _ lt.ne', ?_⟩
  rw [sub_mul, div_mul_cancel₀ _ lt.ne', one_mul, add_sub_cancel_right]

namespace Fan

variable (hf : Fan h o f) (g : Busemann Y)

include hf g

/-- Sector between two tangent rays. -/
theorem sector (x y : X) :
    ∃ F : Coord → Y, Sector F ∧
      (∀ t, 0 ≤ t → F (t,0) = f x t) ∧
      (∀ t, 0 ≤ t → F (0,t) = f y t) := by
  let r (p : Coord) := p.1 + p.2
  let c := dist (f x 1) (f y 1)
  let F (p) := g.point (f x (r p)) (f y (r p)) (p.2 / r p)
  have spec (p) (hp : 0 ≤ p) (z) :
      z = F p ↔ dist (f x (r p)) z ≤ p.2 * c ∧ dist z (f y (r p)) ≤ p.1 * c := by
    obtain ⟨ht,hl,hr⟩ := ratio hp.1 hp.2
    change _ * r p = _ at hl hr
    have d := hf.homogeneous x y (show 0 ≤ r p from add_nonneg hp.1 hp.2)
    have point := g.on_point (f x (r p)) (f y (r p)) ht
    constructor
    · rintro rfl
      exact ⟨point.left.le.trans_eq (by rw [d, ← mul_assoc, hl]),
        point.right.le.trans_eq (by rw [d, ← mul_assoc, hr])⟩
    · rintro ⟨l,k⟩
      refine g.unique (.of_le ht ?_ ?_) point
      · rwa [d, ← mul_assoc, hl]
      · rwa [d, ← mul_assoc, hr]
  refine ⟨F,?_,?_,?_⟩
  · intro p q hp hq t ht
    obtain ⟨z,hz⟩ := g.segment (F p) (F q) ht
    suffices z = F ((1-t) • p + t • q) by rwa [← this]
    rw [spec _ (nn_mix hp hq ht),
      show r ((1-t) • p + t • q) = (1-t) * r p + t * r q by simp [r]; ring]
    obtain ⟨xp,yp⟩ := (spec p hp _).mp rfl
    obtain ⟨xq,yq⟩ := (spec q hq _).mp rfl
    have pr : 0 ≤ r p := add_nonneg hp.1 hp.2
    have qr : 0 ≤ r q := add_nonneg hq.1 hq.2
    have lin {a b d e : ℝ} (ha : a ≤ d*c) (hb : b ≤ e*c) :
        (1-t)*a + t*b ≤ ((1-t)*d + t*e)*c :=
      (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hb ht.1)).trans_eq (by ring)
    exact ⟨(g.convex (hf.on_ray x pr qr ht) hz).trans (lin xp xq),
      (g.convex hz (hf.on_ray y pr qr ht)).trans (lin yp yq)⟩
  · intro t ht
    symm
    rw [spec (t,0) ⟨ht,le_rfl⟩]
    simp [r, hf.homogeneous x y ht, c]
  · intro t ht
    symm
    rw [spec (0,t) ⟨le_rfl,ht⟩]
    simp [r, hf.homogeneous x y ht, c]

theorem double (rig : Rigid Y) (x w : X) {t : ℝ} (ht : 0 ≤ t) :
    dist (f x (2*t)) (f w 1) ^ 2 + dist o w ^ 2 =
      2 * dist (f x t) (f w 1) ^ 2 + 2 * (t * dist o x) ^ 2 := by
  obtain ⟨F,s,sx,sw⟩ := hf.sector g x w
  have e (r) (hr : 0 ≤ r) :
      dist (f x r) (f w 1) = speed F ((r,0)-(0,1)) := by
    rw [← sx _ hr, ← sw _ zero_le_one]
    exact s.dist_eq g ⟨hr,le_rfl⟩ ⟨le_rfl,zero_le_one⟩
  have xlen : t * dist o x = speed F (t,0) := by
    have d := s.dist_eq g (show (0 : Coord) ≤ (t,0) from ⟨ht,le_rfl⟩)
      (show (0 : Coord) ≤ (0,0) from le_rfl)
    rw [sx _ ht, sx _ le_rfl, dist_comm, hf.ray x le_rfl ht, sub_zero, abs_of_nonneg ht,
      show ((0,0) : Coord) = 0 from rfl, sub_zero] at d
    exact d
  have wlen := e 0 le_rfl
  rw [hf.zero x w, hf.ray w le_rfl zero_le_one, sub_zero, abs_one, one_mul] at wlen
  rw [e _ (by positivity), e _ ht, xlen, wlen, ← rig F s,
    show ((t,0) : Coord) - (0,1) + (t,0) = (2*t,0) - (0,1) by ext <;> simp [two_mul],
    show ((t,0) : Coord) - (0,1) - (t,0) = (0,0) - (0,1) by ext <;> simp]

end Fan

private theorem variance {a b u v d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hd : 0 ≤ d) (hle : d ≤ u+v) : 0 ≤ a*u^2 + b*v^2 - a*b*d^2 := by
  have id : a*u^2 + b*v^2 - a*b*(u+v)^2 = (a*u - b*v)^2 := by
    rw [show a = 1-b by linarith]; ring
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hle 2)
    (mul_nonneg ha hb)
  linarith [sq_nonneg (a*u - b*v)]

/-- An infimum argument summing the doubling recurrence. -/
private theorem recur {c : ℝ} (g : ℝ → ℝ)
    (nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (h : ∀ t : ℝ, 0 ≤ t → g (2*t) + c = 2 * g t) :
    c ≤ g 1 := by
  let S := g '' Ici 0
  have sne : S.Nonempty := ⟨g 0,0,self_mem_Ici,rfl⟩
  have sb : BddBelow S := ⟨0, by rintro _ ⟨t,ht,rfl⟩; exact nn t ht⟩
  have lo {t} (ht : (0:ℝ) ≤ t) : sInf S ≤ g t := csInf_le sb ⟨_,ht,rfl⟩
  have step : (sInf S + c) / 2 ≤ sInf S := by
    apply le_csInf sne
    rintro _ ⟨t,ht,rfl⟩
    change 0 ≤ t at ht
    linarith [lo (show 0 ≤ 2*t by positivity), h t ht]
  linarith [lo zero_le_one]

/-- CAT(0) inequality back in X. Use the tangent fan, with the two
opposite rays and the ray to w. The two sectors containing the w ray
are Euclidean, hence the doubling identity for squared distances on
each. We combine these, using that the opposite rays point in opposite
directions, to get the inequality in the fan. -/
theorem Fan.cat (hf : Fan h o f) (g : Busemann Y) (rig : Rigid Y)
    {x y : X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1)
    (hx : dist o x = b * dist x y) (hy : dist o y = a * dist x y) (w : X) :
    dist o w ^ 2 ≤ a * dist x w ^ 2 + b * dist y w ^ 2 - a*b*dist x y ^ 2 := by
  have opp : dist o x + dist o y = dist x y := by
    rw [add_comm, hx, hy, ← add_mul, hab, one_mul]
  let G (t : ℝ) := a * dist (f x t) (f w 1) ^ 2 + b * dist (f y t) (f w 1) ^ 2 -
    a*b*(t * dist x y)^2
  apply le_trans (b := G 1)
  · apply recur G
    · intro t ht
      unfold G
      rw [← hf.opposite x y opp ht]
      apply variance ha hb hab dist_nonneg
      rw [dist_comm (f y t) (f w 1)]
      exact dist_triangle ..
    · intro t ht
      have dx := hf.double g rig x w ht
      have dy := hf.double g rig y w ht
      rw [hx] at dx
      rw [hy] at dy
      unfold G
      linear_combination a * dx + b * dy +
        (2*a*b*(t * dist x y)^2 - dist o w ^ 2) * hab
  · unfold G
    rw [one_mul]
    exact sub_le_sub (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hf.dist_le x w) _) ha)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (hf.dist_le y w) _) hb))
      le_rfl

end OAI.NumberTheory.Langlands.Tensor.Curvature
