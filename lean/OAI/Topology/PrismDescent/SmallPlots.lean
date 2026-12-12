import OAI.CategoryTheory.DG.SimplicialBar
import OAI.Topology.Prism

/-!
A sieve containing all sufficiently small subplots of a prism has aspherical category of elements.
-/

namespace OAI.Topology.PrismDescent

noncomputable section

open _root_.CategoryTheory Functor Opposite
open Set
open OAI.CategoryTheory.DG

set_option backward.isDefEq.respectTransparency false

variable {P Q : Prism} {ε : ℝ}

local instance compact (P : Prism) : CompactSpace P :=
  isCompact_iff_compactSpace.mp P.cell.compact

theorem continuous (r : P ⟶ Q) : Continuous (fun p => (r p : Q)) := by
  obtain ⟨g, h, e⟩ := Prism.piecewiseLinear r
  have t : (AffinePlot.top _).Piecewise g P.s :=
    h.by_piece fun _ ht _ => by
      rintro ⟨a, ha⟩
      exact .one ht (a.continuous_of_finiteDimensional.continuousOn.congr ha)
  exact Topology.IsInducing.subtypeVal.continuous_iff.mpr
    ((congrArg Continuous (funext e)).mp t.continuousOn.domRestrict)

open Prism

structure InterpolationControl (P : Prism) (ε : ℝ) where
  δ : ℝ
  pos : 0 < δ
  near : P → P → Prop
  lower {x y} : dist x y ≤ δ → near x y
  upper {x y} : near x y → dist x y ≤ ε
  stable (a : P) {x y} (h : near x y) {s t : interval} (d : dist s t ≤ δ) :
    near (interpolation a x s) (interpolation a y t)

namespace InterpolationControl

open Prism.WeightInterpolation

private lemma weight_bound {L a x y : ℝ} (h : |x - y| ≤ ε) {s t : interval}
    (d : dist s t * |L| ≤ ε) :
    |weight L a x s - weight L a y t| ≤ ε := by
  change |(s.val : ℝ) - t.val| * |L| ≤ ε at d
  rw [← abs_mul] at d
  unfold weight
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_
    ((abs_min_sub_min_le_max ..).trans (max_le h ?_)))
  · rw [abs_sub_comm, show a - (t.val : ℝ) * L - (a - s.val * L) =
      ((s.val : ℝ) - t.val) * L from by ring]
    exact d
  · rw [show a + (s.val : ℝ) * L - (a + t.val * L) =
      ((s.val : ℝ) - t.val) * L from by ring]
    exact d

private lemma sum_blend {n : SimplexCategory} (a x : simplex n)
    (s : interval) (i) (hi : i ≤ n.len + 1) :
    sum (interpolation a x s) i = cumulative a x s i := by
  induction i with
  | zero =>
    rw [sum_zero, cumulative, sum_zero, sum_zero, WeightInterpolation.fixed (by norm_num)]
  | succ i ih =>
    have e := sum_diff (interpolation a x s) ⟨i, hi⟩
    change sum (interpolation a x s) (i+1) - sum (interpolation a x s) i =
      cumulative a x s (i+1) - cumulative a x s i at e
    rw [ih (by omega)] at e
    linarith

def get (P : Prism) (hε : 0 < ε) : InterpolationControl P ε := by
  induction P with
  | simplex n =>
    let N : ℝ := n.len + 1
    have hN : 1 ≤ N := le_add_of_nonneg_left (Nat.cast_nonneg _)
    let δ := ε/2/N
    have pos : 0 < δ := by unfold δ N; positivity
    have hδ : N * δ = ε/2 := mul_div_cancel₀ _ (by linarith)
    refine ⟨δ, pos, (fun x y =>
      ∀ i, i ≤ n.len + 1 → |sum x i - sum y i| ≤ ε/2), ?_, ?_, ?_⟩
    · intro x y d i hi
      rw [WeightInterpolation.sum, WeightInterpolation.sum, ← Finset.sum_sub_distrib]
      apply (Finset.abs_sum_le_sum_abs ..).trans
      apply (Finset.sum_le_card_nsmul _ _ δ (fun j _ =>
        (dist_le_pi_dist (x.val : Fin (n.len+1) → ℝ) y.val j).trans d)).trans
      rw [nsmul_eq_mul, ← hδ]
      apply mul_le_mul_of_nonneg_right _ pos.le
      unfold N
      exact_mod_cast (Finset.card_filter_le ..).trans (by simp)
    · intro x y h
      change dist (x.val : Fin (n.len+1) → ℝ) y.val ≤ ε
      rw [dist_pi_le_iff hε.le]
      intro i
      rw [Real.dist_eq, ← sum_diff x i, ← sum_diff y i]
      obtain ⟨a, b⟩ := abs_le.mp (h (i.val+1) i.isLt)
      obtain ⟨c, d⟩ := abs_le.mp (h i.val i.isLt.le)
      apply abs_le.mpr
      constructor <;> linarith
    · intro a x y h s t d i hi
      rw [sum_blend _ _ _ _ hi, sum_blend _ _ _ _ hi]
      apply weight_bound (h i hi)
      rw [sub_zero, abs_one, mul_one, ← hδ]
      exact d.trans (le_mul_of_one_le_left pos.le hN)
  | seg a b _ =>
    let N := |b - a| + 1
    have hN : 1 ≤ N := le_add_of_nonneg_left (abs_nonneg _)
    refine ⟨ε/N, by unfold N; positivity, (fun x y => dist x y ≤ ε),
      fun d => d.trans (div_le_self hε.le hN), fun d => d, ?_⟩
    intro u x y h s t d
    change |weight (b-a) u.val x.val s - weight (b-a) u.val y.val t| ≤ ε
    refine weight_bound h ?_
    apply le_trans (b := dist s t * N)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) dist_nonneg
    · exact (le_div_iff₀ (by linarith : 0 < N)).mp d
  | prod P Q p q =>
    have d (x y : P.prod Q) : dist x y =
        max (dist (left x) (left y)) (dist (right x) (right y)) := rfl
    refine ⟨min p.δ q.δ, lt_min p.pos q.pos, (fun x y =>
      p.near (left x) (left y) ∧ q.near (right x) (right y)), ?_, ?_, ?_⟩
    · intro x y h
      rw [d, max_le_iff] at h
      exact ⟨p.lower (le_min_iff.mp h.1).1, q.lower (le_min_iff.mp h.2).2⟩
    · intro x y h
      rw [d]
      exact max_le (p.upper h.1) (q.upper h.2)
    · intro a x y h s t ht
      exact ⟨p.stable (left a) h.1 (le_min_iff.mp ht).1,
        q.stable (right a) h.2 (le_min_iff.mp ht).2⟩

lemma near_self (r : InterpolationControl P ε) (x : P) : r.near x x :=
  r.lower (by rw [dist_self]; exact r.pos.le)

end InterpolationControl

structure Collection (P : Prism) where
  has {Q : Prism} : (Q ⟶ P) → Prop

namespace Collection

def Local (S : Collection P) : Prop :=
  ∀ p : P, ∃ U : Set P, IsOpen U ∧ p ∈ U ∧
    ∀ (Q : Prism) (r : Q ⟶ P), range r ⊆ U → S.has r

structure PlotOver (S : Collection P) where
  dom : Prism
  map : dom ⟶ P
  ok : S.has map

variable {S T : Collection P}

instance : SmallCategory (PlotOver S) where
  Hom x y := {r : y.dom ⟶ x.dom // r ≫ x.map = y.map}
  id _ := ⟨𝟙 _, rfl⟩
  comp f g := ⟨g.val ≫ f.val, by rw [Category.assoc, f.prop, g.prop]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

theorem Local.const (h : S.Local) (Q : Prism) (p : P) : S.has (const Q p) := by
  obtain ⟨_, _, hp, ht⟩ := h p
  apply ht
  rintro _ ⟨_, rfl⟩
  exact hp

def pull (S : Collection P) (f : Q ⟶ P) : Collection Q :=
  ⟨fun r => S.has (r ≫ f)⟩

theorem Local.pull (h : S.Local) (f : Q ⟶ P) : (S.pull f).Local := by
  intro q
  obtain ⟨U, hU, hp, ht⟩ := h (f q)
  refine ⟨f ⁻¹' U, hU.preimage (continuous f), hp, fun R r hr => ht R _ ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hr (mem_range_self x)

def Sub (S T : Collection P) : Prop :=
  ∀ {Q : Prism} (r : Q ⟶ P), S.has r → T.has r

def inc (sub : Sub S T) : S.PlotOver ⥤ T.PlotOver where
  obj x := ⟨_, x.map, sub _ x.ok⟩
  map f := ⟨f.val, f.prop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private def overPullback (sub : Sub S T) (x : T.PlotOver) :
    StructuredArrow x (inc sub) ⥤ (S.pull x.map).PlotOver where
  obj y := ⟨_, y.hom.val, by
    change S.has (_ ≫ _)
    rw [y.hom.prop]
    exact y.right.ok⟩
  map f := ⟨f.right.val, congrArg Subtype.val (StructuredArrow.w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem overPullback_equiv (sub : Sub S T) (x : T.PlotOver) :
    (overPullback sub x).IsEquivalence := by
  have : (overPullback sub x).Faithful :=
    ⟨fun h => by
      have e := congrArg Subtype.val h
      exact StructuredArrow.hom_ext _ _ (Subtype.ext e)⟩
  have : (overPullback sub x).Full := by
    constructor
    intro y z f
    have hy : y.hom.val ≫ x.map = y.right.map := y.hom.prop
    have hz : z.hom.val ≫ x.map = z.right.map := z.hom.prop
    have hf : f.val ≫ y.hom.val = z.hom.val := f.prop
    have w : f.val ≫ y.right.map = z.right.map := by
      rw [← hy, ← Category.assoc, hf, hz]
    exact ⟨StructuredArrow.homMk ⟨f.val, w⟩ (Subtype.ext hf), rfl⟩
  have : (overPullback sub x).EssSurj := by
    constructor
    intro y
    let z : S.PlotOver := ⟨_, y.map ≫ x.map, y.ok⟩
    exact ⟨StructuredArrow.mk (Y := z) ⟨y.map, rfl⟩, ⟨Iso.refl _⟩⟩
  exact {}

def smallPlots (r : InterpolationControl P ε) : Collection P :=
  ⟨fun f => ∀ x y, r.near (f x) (f y)⟩

lemma local_smallPlots (r : InterpolationControl P ε) : (smallPlots r).Local := by
  intro p
  refine ⟨Metric.ball p (r.δ/2), Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos r.pos), fun _ f h x y => r.lower ?_⟩
  apply (dist_triangle_right (f x) (f y) p).trans
  exact (add_le_add
    (Metric.mem_ball.mp (h (mem_range_self x))).le
    (Metric.mem_ball.mp (h (mem_range_self y))).le).trans (add_halves _).le

theorem Local.contains (h : S.Local) :
    ∃ (ε : ℝ) (r : InterpolationControl P ε), Sub (smallPlots r) S := by
  choose U hU hp ht using h
  obtain ⟨d, pos, cover⟩ := lebesgue_number_lemma_of_metric
    isCompact_univ hU (fun x _ => mem_iUnion.mpr ⟨x, hp x⟩)
  let r := InterpolationControl.get P (half_pos pos)
  refine ⟨_, r, ?_⟩
  intro Q f hf
  obtain ⟨p, h⟩ := cover (f Q.point) (mem_univ _)
  apply ht p
  rintro _ ⟨x, rfl⟩
  exact h (Metric.mem_ball.mpr
    ((r.upper (hf x Q.point)).trans_lt (half_lt_self pos)))

namespace SmallPlots

variable (r : InterpolationControl P ε)

abbrev PlotsOver := (smallPlots r).PlotOver

def slide (s : interval) : PlotsOver r ⥤ PlotsOver r where
  obj x :=
    ⟨_, interpolationMap (const _ P.point) x.map (const _ s),
      fun u v => r.stable _ (x.ok u v) (by change dist s s ≤ _; rw [dist_self]; exact r.pos.le)⟩
  map {x y} f := ⟨f.val, by
    apply Prism.ext
    intro u
    exact congrArg (fun a => interpolation P.point a s) (ConcreteCategory.congr_hom f.prop u)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def parametrizedSlide {T : Prism} (w : T ⟶ interval)
    (hw : ∀ s t : T, dist (w s) (w t) ≤ r.δ) :
    PlotsOver r ⥤ PlotsOver r where
  obj x :=
    ⟨x.dom.prod T, interpolationMap (const _ P.point)
        (fst _ _ ≫ x.map) (snd _ _ ≫ w),
      fun u v => r.stable _ (x.ok (left u) (left v)) (hw (right u) (right v))⟩
  map {x y} f := ⟨prodMap f.val (𝟙 T), by
    apply Prism.ext
    intro u
    exact congrArg (fun a => interpolation P.point a (w (right u)))
      (ConcreteCategory.congr_hom f.prop (left u))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def specialize {T : Prism} (w : T ⟶ interval)
    (hw : ∀ s t : T, dist (w s) (w t) ≤ r.δ) (s : T) :
    parametrizedSlide r w hw ⟶ slide r (w s) where
  app x := ⟨onLeft x.dom s, rfl⟩
  naturality _ _ _ := rfl

theorem zigzag_near {s t : interval} (h : (s.val : ℝ) ≤ t.val)
    (d : (t.val : ℝ) - s.val ≤ r.δ) :
    Zigzag (slide r s) (slide r t) := by
  let T := seg s.val t.val h
  let w : T ⟶ interval :=
    ⟨fun x => ⟨x.val, s.prop.1.trans x.prop.1, x.prop.2.trans t.prop.2⟩,
      AffinePlot.IsPLMap.id T.cell⟩
  have hw (u v : T) : dist (w u) (w v) ≤ r.δ := by
    change |(u.val : ℝ) - v.val| ≤ r.δ
    obtain ⟨a, b⟩ := u.prop
    obtain ⟨c, e⟩ := v.prop
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact (Zigzag.of_hom (specialize r w hw ⟨s.val, le_rfl, h⟩)).symm.trans
    (Zigzag.of_hom (specialize r w hw ⟨t.val, h, le_rfl⟩))

theorem zigzag_endpoints : Zigzag (slide r 0) (slide r 1) := by
  let t (n : ℕ) : interval :=
    ⟨min (n*r.δ) 1, le_min (mul_nonneg (Nat.cast_nonneg _) r.pos.le) zero_le_one,
      min_le_right _ _⟩
  have z : t 0 = 0 := Subtype.ext (show min ((↑(0 : ℕ) : ℝ)*r.δ) 1 = 0 by simp)
  have go (n) : Zigzag (slide r 0) (slide r (t n)) := by
    induction n with
    | zero => rw [z]
    | succ n ih =>
      apply ih.trans
      apply zigzag_near r
      · exact min_le_min
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) r.pos.le) le_rfl
      · change min ((↑(n+1) : ℝ)*r.δ) 1 - min _ _ ≤ r.δ
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rcases le_total (n*r.δ) 1 with h|h
        · rw [min_eq_left h]
          linarith [min_le_left (n*r.δ+r.δ) 1]
        · rw [min_eq_right h]
          linarith [min_le_right (n*r.δ+r.δ) 1, r.pos]
  obtain ⟨n, hn⟩ := exists_nat_gt (1/r.δ)
  have e : t n = 1 := Subtype.ext (min_eq_right ((div_lt_iff₀ r.pos).mp hn).le)
  exact e ▸ go n

def last : slide r 1 ⟶ 𝟭 _ where
  app _ := ⟨𝟙 _, ext (fun _ => interpolation_one ..)⟩
  naturality _ _ _ := rfl

def basePlot : PlotsOver r :=
  ⟨_, const unit P.point, fun _ _ => r.near_self _⟩

def first : (Functor.const (PlotsOver r)).obj (basePlot r) ⟶ slide r 0 where
  app _ := ⟨const _ unit.point, ext (fun _ => (interpolation_zero ..).symm)⟩
  naturality _ _ _ := rfl

theorem aspheric : Aspheric (PlotsOver r) :=
  .zigzag (((Zigzag.of_hom (first r)).trans ((zigzag_endpoints r).trans
    (Zigzag.of_hom (last r)))).symm)

end SmallPlots

theorem Local.aspheric (h : S.Local) : Aspheric S.PlotOver := by
  rw [aspheric_iff_nerveFillsBoundaries]
  intro n
  induction n generalizing P with
  | zero =>
    exact NerveFillsBoundaries.zero ⟨unit, _, h.const unit P.point⟩
  | succ n ih =>
    obtain ⟨ε, r, sub⟩ := h.contains
    refine (nerveFillsBoundaries_structured (inc sub) ?_).2
      ((SmallPlots.aspheric r).nerveFillsBoundaries (n+1))
    intro x
    have := overPullback_equiv sub x
    exact (nerveFillsBoundaries_iff_equiv n (overPullback sub x).asEquivalence).mpr
      (ih ((local_smallPlots r).pull x.map))

end Collection

end

end OAI.Topology.PrismDescent
