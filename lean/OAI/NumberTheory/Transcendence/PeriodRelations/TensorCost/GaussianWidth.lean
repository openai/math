module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry
public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic

/-!
# Perimeter and Gaussian width; the test geometry

Fix a horizontal projection. Every vertical line across the range
meets a unique lower side, using half-open horizontal intervals.
We construct these sides by a sweep in slope, and thus also get
finiteness. This yields the perimeter formula by averaging over
projection directions.

We then collect facts on the shapes for the geometric amplifier,
including the stencil cover check.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

open scoped RealInnerProductSpace

namespace Sweep

def X (g : Plane) : Plane →ₗ[ℝ] ℝ := (innerSL ℝ g).toLinearMap

lemma X_eq (g x : Plane) : X g x = ⟪x, g⟫ := real_inner_comm x g

def Y (g : Plane) (m : ℝ) : Plane →ₗ[ℝ] ℝ :=
  X (Cap.orth g) - m • X g

lemma Y_eq (g : Plane) (m : ℝ) (x : Plane) :
    Y g m x = X (Cap.orth g) x - m * X g x := rfl

variable {g : Plane} {m : ℝ}

lemma coord_ext (hg : g ≠ 0) {x y : Plane}
    (h : X g x = X g y) (h' : Y g m x = Y g m y) : x = y := by
  rw [Y_eq, Y_eq, h, sub_left_inj] at h'
  simp only [X_eq] at h h'
  exact ext_inner_right ℝ fun z => mul_right_cancel₀ (show ‖g‖^2 ≠ 0 by positivity)
    (by rw [Cap.projection, Cap.projection, h, h'])

lemma det_XY (g : Plane) (m : ℝ) (p q : Plane) :
    ‖g‖^2 * det p q = X g p * Y g m q - Y g m p * X g q := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [det, Real.inner_apply, Y_eq, X_eq, PiLp.inner_apply, Cap.orth, Fin.sum_univ_two]
  simp
  ring

variable {A : Set Plane} {a b : Plane}

/-- Description of lower side via minimizing the oblique coordinate. -/
structure Low (g : Plane) (m : ℝ) (A : Set Plane) (a b : Plane) : Prop where
  left : a ∈ A
  right : b ∈ A
  lt : X g a < X g b
  level : Y g m b = Y g m a
  minimal : ∀ z ∈ A, Y g m a ≤ Y g m z
  hull : ∀ z ∈ A, Y g m z = Y g m a → X g z ∈ Set.Icc (X g a) (X g b)

lemma side_iff (hg : g ≠ 0) (hl : X g a < X g b)
    (he : Y g m b = Y g m a) : Side A a b ↔ Low g m A a b := by
  have im (f : Plane →ₗ[ℝ] ℝ) : f '' segment ℝ a b = segment ℝ (f a) (f b) :=
    image_segment ℝ f.toAffineMap a b
  have ix (z : Plane) (hz : Y g m z = Y g m a) :
      z ∈ segment ℝ a b ↔ X g z ∈ Set.Icc (X g a) (X g b) := by
    rw [← segment_eq_Icc hl.le, ← im]
    refine ⟨Set.mem_image_of_mem _, ?_⟩
    rintro ⟨w, hw, h⟩
    suffices w = z by rwa [← this]
    apply coord_ext hg h (m := m)
    have := Set.mem_image_of_mem (Y g m) hw
    rwa [im, he, ← hz, segment_same, Set.mem_singleton_iff] at this
  have hm (z : Plane) :
      ‖g‖^2 * det (b-a) (z-a) =
        (X g b - X g a) * (Y g m z - Y g m a) := by
    simp [det_XY g m, map_sub, he]
  have p : 0 < ‖g‖^2 := by positivity
  have q := sub_pos.mpr hl
  have hs z : (0 ≤ det (b-a) (z-a)) ↔ Y g m a ≤ Y g m z := by
    rw [← mul_nonneg_iff_of_pos_left p, hm, mul_nonneg_iff_of_pos_left q, sub_nonneg]
  have heq z : det (b-a) (z-a) = 0 ↔ Y g m z = Y g m a := by
    rw [← mul_eq_zero_iff_left p.ne', hm, mul_eq_zero_iff_left q.ne', sub_eq_zero]
  simp only [Side, hs, heq]
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, hl, he, fun z h' => (h.2.2.2 z h').1, ?_⟩, ?_⟩
  · exact fun z hz hy => (ix z hy).mp ((h.2.2.2 z hz).2 hy)
  · intro h
    exact ⟨ne_of_apply_ne _ hl.ne, h.left, h.right, fun z hz =>
      ⟨h.minimal z hz, fun hy => (ix z hy).mpr (h.hull z hz hy)⟩⟩

def slope (g a b : Plane) : ℝ :=
  (X (Cap.orth g) b - X (Cap.orth g) a) / (X g b - X g a)

lemma Y_le_left (hx : X g a < X g b) : Y g m a ≤ Y g m b ↔ m ≤ slope g a b := by
  rw [slope, le_div_iff₀ (sub_pos.mpr hx), Y_eq, Y_eq]
  constructor <;> intro h <;> linarith only [h]

lemma Y_le_right (hx : X g a < X g b) : Y g m b ≤ Y g m a ↔ slope g a b ≤ m := by
  rw [slope, div_le_iff₀ (sub_pos.mpr hx), Y_eq, Y_eq]
  constructor <;> intro h <;> linarith only [h]

lemma side_low (hg : g ≠ 0) (hx : X g a < X g b) :
    Side A a b ↔ Low g (slope g a b) A a b :=
  side_iff hg hx (le_antisymm ((Y_le_right hx).mpr le_rfl) ((Y_le_left hx).mpr le_rfl))

variable {u : ℝ} {c d : Plane}

lemma Low.same (hg : g ≠ 0) (h : Low g m A a b) (k : Low g m A c d) :
    a = c ∧ b = d := by
  have e := le_antisymm (h.minimal _ k.left) (k.minimal _ h.left)
  refine ⟨coord_ext hg ?_ e, coord_ext hg ?_ (h.level.trans (e.trans k.level.symm))⟩
  · exact le_antisymm (h.hull _ k.left e.symm).1 (k.hull _ h.left e).1
  · exact le_antisymm (k.hull _ h.right (h.level.trans e)).2
      (h.hull _ k.right (k.level.trans e.symm)).2

lemma Low.le {m' : ℝ} (h : Low g m A a b) (k : Low g m' A c d) (hx : X g a < X g d) :
    m ≤ m' :=
  le_trans ((Y_le_left hx).mp (h.minimal _ k.right))
    ((Y_le_right hx).mp (k.level.le.trans (k.minimal _ h.left)))

lemma unique_side (hg : g ≠ 0) (h : Side A a b) (k : Side A c d)
    (hx : u ∈ Set.Ico (X g a) (X g b)) (kx : u ∈ Set.Ico (X g c) (X g d)) :
    a = c ∧ b = d := by
  rw [side_low hg (hx.1.trans_lt hx.2)] at h
  rw [side_low hg (kx.1.trans_lt kx.2)] at k
  have e := le_antisymm (h.le k (hx.1.trans_lt kx.2)) (k.le h (kx.1.trans_lt hx.2))
  rw [e] at h
  exact Low.same hg h k

lemma Low.convexHull (h : Low g m A a b) :
    Low g m (_root_.convexHull ℝ A) a b := by
  let y := Y g m a
  have hb : _root_.convexHull ℝ A ⊆ {z | y ≤ Y g m z ∧
      (Y g m z = y → X g z ∈ Set.Icc (X g a) (X g b))} := by
    refine convexHull_min (fun z hz => ⟨h.minimal z hz, h.hull z hz⟩) ?_
    rw [convex_iff_forall_pos]
    rintro c ⟨hc, ic⟩ d ⟨hd, id⟩ r s hr hs e
    simp only [Set.mem_ofPred, map_add, map_smul]
    refine ⟨convex_Ici y hc hd hr.le hs.le e, fun he => convex_Icc _ _ (ic ?_) (id ?_)
      hr.le hs.le e⟩
    · refine le_antisymm (le_of_not_gt fun hh => ?_) hc
      have := add_lt_add_of_lt_of_le (smul_lt_smul_of_pos_left hh hr)
        (smul_le_smul_of_nonneg_left hd hs.le)
      rw [he, ← add_smul, e, one_smul] at this
      exact lt_irrefl _ this
    · refine le_antisymm (le_of_not_gt fun hh => ?_) hd
      have := add_lt_add_of_le_of_lt (smul_le_smul_of_nonneg_left hc hr.le)
        (smul_lt_smul_of_pos_left hh hs)
      rw [he, ← add_smul, e, one_smul] at this
      exact lt_irrefl _ this
  exact ⟨subset_convexHull _ _ h.left, subset_convexHull _ _ h.right, h.lt, h.level,
    fun _ hz => (hb hz).1, fun _ hz => (hb hz).2⟩

lemma get_slope {L R : Finset Plane} (hl : L.Nonempty) (hr : R.Nonempty)
    (hlr : ∀ a ∈ L, ∀ b ∈ R, X g a < X g b) :
    ∃ m y : ℝ, (∃ a ∈ L, Y g m a = y) ∧ (∃ b ∈ R, Y g m b = y) ∧
      ∀ z ∈ L ∪ R, y ≤ Y g m z := by
  -- First slope at which some right point gets under all left points
  let beneath b := L.sup' hl (fun a => slope g a b)
  obtain ⟨b, hb, hb'⟩ := R.exists_min_image beneath hr
  let m := beneath b
  have under (a) (ha : a ∈ L) : Y g m b ≤ Y g m a :=
    (Y_le_right (hlr a ha b hb)).mpr (L.le_sup' (fun a => slope g a b) ha)
  have over z (hz : z ∈ R) : ∃ a ∈ L, Y g m a ≤ Y g m z := by
    have : m ≤ L.sup' hl (fun a => slope g a z) := hb' z hz
    obtain ⟨a, ha, h⟩ := (Finset.le_sup'_iff _).mp this
    exact ⟨a, ha, (Y_le_left (hlr a ha z hz)).mpr h⟩
  obtain ⟨a, ha, h⟩ := over b hb
  refine ⟨m, Y g m b, ⟨a, ha, le_antisymm h (under a ha)⟩, ⟨b, hb, rfl⟩, ?_⟩
  rintro z hz
  rcases Finset.mem_union.mp hz with h | h
  · exact under z h
  · obtain ⟨w, hw, e⟩ := over z h
    exact (under w hw).trans e

open Cap
variable {s : Finset Plane}
abbrev H (s : Finset Plane) := convexHull ℝ (s : Set Plane)

lemma xmax (hs : s.Nonempty) (g : Plane) : ∃ a ∈ s, X g a = support s g := by
  simpa [support, hs, X_eq, eq_comm] using Finset.exists_mem_eq_sup' hs (fun a => ⟪a, g⟫)

lemma supports_nonneg (s : Finset Plane) (g : Plane) : -support s (-g) ≤ support s g := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp [support]
  have := le_support hx (-g)
  rw [inner_neg_right] at this
  exact (neg_le.mp this).trans (le_support hx g)

lemma H_le {z : Plane} (hz : z ∈ H s) (g : Plane) : X g z ≤ support s g := by
  apply show H s ⊆ X g ⁻¹' Set.Iic (support s g) from ?_
  · exact hz
  · refine convexHull_min (fun x hx => ?_) ((convex_Iic _).linear_preimage _)
    simpa [X_eq] using le_support hx g

lemma H_ge {z : Plane} (hz : z ∈ H s) (g : Plane) : -support s (-g) ≤ X g z := by
  rw [neg_le]
  simpa [X_eq] using H_le hz (-g)

lemma exists_side (hu : u ∈ Set.Ico (-support s (-g)) (support s g)) :
    ∃ a ∈ s, ∃ b ∈ s, Side (H s) a b ∧ u ∈ Set.Ico (X g a) (X g b) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [support] at hu
  let L := s.filter fun a => X g a ≤ u
  let R := s.filter fun a => u < X g a
  have hl : L.Nonempty := by
    obtain ⟨x, hx, e⟩ := xmax hs (-g)
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, by simpa [← e, X_eq] using hu.1⟩⟩
  have hr : R.Nonempty := by
    obtain ⟨x, hx, e⟩ := xmax hs g
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, e.symm ▸ hu.2⟩⟩
  obtain ⟨m, y, ⟨c, hc, ec⟩, ⟨d, hd, ed⟩, h⟩ := get_slope (g := g) hl hr
    (fun _ hc _ hd => lt_of_le_of_lt (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hd).2)
  let F := s.filter fun a => Y g m a = y
  have hc' : c ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ec⟩
  have hd' : d ∈ F := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, ed⟩
  obtain ⟨a, ha, ha'⟩ := F.exists_min_image (X g) ⟨_, hc'⟩
  obtain ⟨b, hb, hb'⟩ := F.exists_max_image (X g) ⟨_, hc'⟩
  obtain ⟨ha, ea⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb, eb⟩ := Finset.mem_filter.mp hb
  have la := (ha' _ hc').trans (Finset.mem_filter.mp hc).2
  have lb : u < X g b := lt_of_lt_of_le (Finset.mem_filter.mp hd).2 (hb' _ hd')
  have low : Low g m (s : Set Plane) a b := by
    refine ⟨ha, hb, la.trans_lt lb, eb.trans ea.symm, ?_, ?_⟩
    · intro z hz
      refine ea.le.trans (h z ?_)
      simpa [L, R, (show z ∈ s from hz)] using le_or_gt (X g z) u
    · intro z hz e
      have hz' : z ∈ F := Finset.mem_filter.mpr ⟨hz, e.trans ea⟩
      exact ⟨ha' z hz', hb' z hz'⟩
  have hg : g ≠ 0 := by
    intro eg
    simpa [X_eq, eg] using low.lt
  exact ⟨a, ha, b, hb, (side_iff hg low.lt low.level).mpr low.convexHull, la, lb⟩

abbrev sides (s : Finset Plane) := {e : Plane × Plane | Side (H s) e.1 e.2}

lemma finite (s : Finset Plane) : (sides s).Finite := by
  refine (s.finite_toSet.prod s.finite_toSet).subset ?_
  rintro ⟨a, b⟩ (h : Side (H s) a b)
  let g := b - a
  have hg : g ≠ 0 := sub_ne_zero.mpr h.1.symm
  have hx : X g a < X g b := by
    rw [← sub_pos, ← map_sub, X_eq]
    change 0 < ⟪g, g⟫
    rw [real_inner_self_eq_norm_sq]
    positivity
  obtain ⟨c, hc, d, hd, k, e⟩ :=
    exists_side ⟨H_ge h.2.1 _, hx.trans_le (H_le h.2.2.1 _)⟩
  obtain ⟨rfl, rfl⟩ := unique_side hg h k ⟨le_rfl, hx⟩ e
  exact ⟨hc, hd⟩

open MeasureTheory

lemma sweep (s : Finset Plane) [Fintype (sides s)] (g : Plane) :
    support s g + support s (-g) =
      ∑ e : sides s, max ⟪e.val.2 - e.val.1, g⟫ 0 := by
  have heq : Set.Ico (-support s (-g)) (support s g) =
      ⋃ e : sides s, Set.Ico (X g e.val.1) (X g e.val.2) := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · intro ht
      obtain ⟨a, _, b, _, h, hx⟩ := exists_side ht
      exact ⟨⟨⟨a, b⟩, h⟩, hx⟩
    · rintro ⟨⟨e, h⟩, hx⟩
      exact ⟨(H_ge h.2.1 _).trans hx.1, hx.2.trans_le (H_le h.2.2.1 _)⟩
  have hm := congrArg volume.real heq
  rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr (supports_nonneg s g)),
    measureReal_iUnion_fintype _ (fun _ => measurableSet_Ico) (fun _ => by simp)] at hm
  · simpa only [Real.volume_real_Ico, sub_neg_eq_add, X_eq, inner_sub_left] using hm
  · rintro ⟨e, h⟩ ⟨f, k⟩ ne
    apply Set.disjoint_left.mpr
    intro t he hf
    have hg : g ≠ 0 := by
      intro eg
      simp [X_eq, eg] at he
    obtain ⟨l, r⟩ := unique_side hg h k he hf
    exact ne (Subtype.ext (Prod.ext l r))

lemma sweep' (s : Finset Plane) [Fintype (sides s)] (g : Plane) :
    support s g + support s (-g) =
      (∑ e : sides s, |⟪e.val.2 - e.val.1, g⟫|) / 2 := by
  have e := congrArg₂ (· + ·) (sweep s g) (sweep s (-g))
  have add (x : ℝ) : max x 0 + max (-x) 0 = |x| := by grind [abs_eq_max_neg]
  simp only [neg_neg, ← Finset.sum_add_distrib, inner_neg_right, add] at e
  linarith

open ProbabilityTheory Filter

lemma formula (s : Finset Plane) : Δ s = width s := by
  -- Pairing and Gaussian normalization, as in Flat.Geometry width_triangle
  let := (finite s).fintype
  have hμ : MeasurePreserving (fun g => -g) μ μ :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) μ :=
    (hμ.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂μ) = ∫ g, support s g ∂μ := by
    rw [← integral_map hμ.measurable.aemeasurable (f := support s)
      (by rwa [hμ.map_eq]), hμ.map_eq]
  have hi' := integral_congr_ae (μ := μ) (.of_forall (sweep' s))
  rw [integral_add (integrable s) hn, hm, integral_div,
    integral_finsetSum _ (fun _ _ => (integ _).abs)] at hi'
  have hi'' := congrArg (√(2 * Real.pi) * ·) hi'
  simp only [← mul_div_assoc, Finset.mul_sum, abs_projection] at hi''
  rw [← Finset.mul_sum] at hi''
  rw [width_eq]
  change (∑ᶠ e : sides s, dist e.val.1 e.val.2) / _ = _
  simp only [finsum_eq_sum_of_fintype, dist_eq_norm_sub']
  linarith

end Sweep

open Cap
open MeasureTheory
open scoped Pointwise

section Width

variable {S T : Finset Plane}

lemma width_empty : width ∅ = 0 := by simp [width]

lemma width_singleton (p : Plane) : width {p} = 0 := by
  simpa using width_pair p p

lemma width_mono (hn : S.Nonempty) (h : S ⊆ T) : width S ≤ width T := by
  rw [width_eq, width_eq]
  apply mul_le_mul_of_nonneg_left (integral_mono (integrable S) (integrable T) _) (by positivity)
  intro g
  rw [support, dite_eq_left hn]
  exact Finset.sup'_le _ _ fun x hx => le_support (h hx) _

lemma width_nonneg (S : Finset Plane) : 0 ≤ width S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact width_empty.ge
  · simpa [width_singleton] using
      width_mono (Finset.singleton_nonempty x) (Finset.singleton_subset_iff.mpr hx)

lemma width_add (hS : S.Nonempty) (hT : T.Nonempty) :
    width (S + T) = width S + width T := by
  rw [width_eq, width_eq, width_eq, ← mul_add, ← integral_add (integrable S) (integrable T)]
  congr 1
  refine integral_congr_ae (.of_forall fun g => le_antisymm ?_ ?_)
  · rw [support, dite_eq_left (hS.add hT)]
    refine Finset.sup'_le _ _ fun z hz => ?_
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
    rw [inner_add_left]
    exact add_le_add (le_support hx g) (le_support hy g)
  · obtain ⟨x, hx, e⟩ := Sweep.xmax hS g
    obtain ⟨y, hy, f⟩ := Sweep.xmax hT g
    dsimp only
    rw [← e, ← f, ← map_add, Sweep.X_eq]
    exact le_support (Finset.add_mem_add hx hy) _

lemma width_translate (S : Finset Plane) (p : Plane) :
    width ({p} + S) = width S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  rw [width_add (Finset.singleton_nonempty p) h, width_singleton, zero_add]

end Width

namespace Test

variable (t : Test)

def a := plus - u t.η
def b := minus - u t.η
def c := t.b - t.a
def d := t.a + t.a + t.b
def e := t.a + t.b + t.b

lemma norm_c : ‖t.c‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  norm_num [EuclideanSpace.norm_sq_eq, c, a, b, plus, minus, u, Fin.sum_univ_two]

lemma norm_a : ‖t.a‖ = √(1/4 + t.η^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [EuclideanSpace.norm_sq_eq, a, plus, u, Fin.sum_univ_two]

lemma norm_b : ‖t.b‖ = √(1/4 + t.η^2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [EuclideanSpace.norm_sq_eq, b, minus, u, Fin.sum_univ_two]

lemma v_eq : v t.η = u t.η - t.d := by
  ext i
  fin_cases i <;> simp [v, u, d, a, b, plus, minus] <;> ring

lemma w_eq : w t.η = u t.η - t.e := by
  ext i
  fin_cases i <;> simp [w, u, e, a, b, plus, minus] <;> ring

def queryCost : ℝ :=
  width {u t.η, plus, minus} + width (triangle t.η)

lemma first_width :
    width {u t.η, plus, minus} = (‖t.a‖ + 1 + ‖t.b‖) / 2 := by
  rw [width_triangle, perim3]
  have hc : minus - plus = t.c := by simp [c, a, b]
  rw [dist_eq_norm_sub', dist_eq_norm_sub', dist_eq_norm, hc, norm_c]
  rfl

lemma second_width :
    width (triangle t.η) = (‖t.d‖ + 1 + ‖t.e‖) / 2 := by
  have hc : t.e - t.d = t.c := by unfold e d c; abel
  simp only [triangle, width_triangle, perim3, t.v_eq, t.w_eq]
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm_sub']
  simp [hc, norm_c]

lemma value_eq : t.value = bits t.Pass + t.queryCost * bits t.Sym := by
  rw [value, Sweep.formula, queryCost, t.first_width, t.norm_a, t.norm_b, bits_prod]
  ring

lemma value_nonneg : 0 ≤ t.value := by
  rw [value_eq, queryCost]
  exact add_nonneg (bits_nonneg _) (mul_nonneg
    (add_nonneg (width_nonneg _) (width_nonneg _)) (bits_nonneg _))

/-- Auxiliary label clone shape S. -/
def shape : Finset Plane :=
  {3 • (t.a + t.b)} +
    ({0, -t.a, -t.b} + {0, -t.d, -t.e} + {0, t.a} + {0, t.b})

lemma shape_nonempty : t.shape.Nonempty := by simp [shape]

lemma shape_width : width t.shape = t.queryCost + (‖t.a‖ + ‖t.b‖) := by
  have hab : t.b - t.a = t.c := rfl
  have hed : t.e - t.d = t.c := by unfold e d c; abel
  rw [shape, width_translate, width_add, width_add, width_add, width_pair, width_pair,
    width_triangle, width_triangle, queryCost, t.first_width, t.second_width]
  · simp only [perim3, dist_eq_norm, neg_sub_neg]
    simp [hab, hed, norm_c, add_assoc]
  all_goals simp

/-- Axes: 0 and five more. -/
abbrev Axis := Fin 6

def step : Axis → Plane :=
  ![t.c, t.c, t.a + t.a, t.b + t.b, t.d, t.e]

lemma sum_step_norm : (∑ i, ‖t.step i‖) = width t.shape + t.queryCost := by
  rw [t.shape_width, queryCost, t.first_width, t.second_width]
  simp [step, Fin.sum_univ_succ, ← two_smul ℝ, norm_smul, norm_c]
  ring

namespace Stencil

-- Finite check in coordinates
abbrev Vec := ℤ × ℤ
def A : Vec := (1, 0)
def B : Vec := (0, 1)
def C := B - A
def D := A + A + B
def E := A + B + B

def pool : List Vec := do
  let x ← [0, -A, -B]
  let y ← [0, -D, -E]
  let z ← [0, A]
  let w ← [0, B]
  return 3 • (A + B) + (x + y + z + w)

def bit (b : Bool) (x : Vec) := if b then x else 0

lemma coverPool : ∀ i j k l m : Bool,
    let p := A + (bit i C + bit j (A+A) + bit k (B+B) + bit l D + bit m E)
    (A + p ∈ pool ∧ B + p ∈ pool) ∨ p ∈ pool ∨ p - D ∈ pool ∨ p - E ∈ pool := by
  decide +kernel

def send : Vec →+ Plane where
  toFun v := v.1 • t.a + v.2 • t.b
  map_zero' := by simp
  map_add' v w := by simp [add_smul]; abel

lemma A_eq : send t A = t.a := by simp [A, send]
lemma B_eq : send t B = t.b := by simp [B, send]
lemma C_eq : send t C = t.c := by simp [C, c, A_eq, B_eq]
lemma D_eq : send t D = t.d := by simp [D, d, A_eq, B_eq]
lemma E_eq : send t E = t.e := by simp [E, e, A_eq, B_eq]
lemma bit_eq (b : Bool) (v : Vec) : send t (bit b v) = if b then send t v else 0 := by
  cases b <;> simp [bit]

lemma mem_shape {p : Vec} (h : p ∈ pool) : send t p ∈ t.shape := by
  simp only [pool, List.bind_eq_flatMap, List.mem_flatMap,
    show ∀ x : Vec, (pure x : List Vec) = [x] from fun _ => rfl,
    List.mem_singleton] at h
  obtain ⟨x, hx, y, hy, z, hz, w, hw, rfl⟩ := h
  rw [map_add, map_nsmul, map_add, A_eq, B_eq, map_add, map_add, map_add]
  apply Finset.add_mem_add (Finset.mem_singleton_self _)
  refine Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add ?_ ?_) ?_) ?_
  · simp at hx; rcases hx with rfl | rfl | rfl <;> simp [A_eq, B_eq]
  · simp at hy; rcases hy with rfl | rfl | rfl <;> simp [D_eq, E_eq]
  · simp at hz; rcases hz with rfl | rfl <;> simp [A_eq]
  · simp at hw; rcases hw with rfl | rfl <;> simp [B_eq]

end Stencil

open Stencil in
/-- Geometric fact for the stencil protocol. Corner shift sum omitting
axis 0. Label can be read at both output sites, or at one of the three
input sites. -/
lemma stencil (J : Finset Axis) (hJ : 0 ∉ J) :
    let p := t.a + ∑ i ∈ J, t.step i
    (t.a + p ∈ t.shape ∧ t.b + p ∈ t.shape) ∨
      p ∈ t.shape ∨ p - t.d ∈ t.shape ∨ p - t.e ∈ t.shape := by
  let h (i : Axis) := decide (i ∈ J)
  let z := A + (bit (h 1) C + bit (h 2) (A+A) + bit (h 3) (B+B) + bit (h 4) D + bit (h 5) E)
  have ez : t.a + ∑ i ∈ J, t.step i = send t z := by
    rw [show (∑ i ∈ J, t.step i) = ∑ i, if i ∈ J then t.step i else 0 by simp]
    rw [Fin.sum_univ_succ]
    simp [z, h, bit_eq, A_eq, B_eq, C_eq, D_eq, E_eq, step, Fin.sum_univ_succ, hJ, add_assoc]
  dsimp only
  rw [ez, ← A_eq, ← B_eq, ← D_eq, ← E_eq, ← map_add, ← map_add, ← map_sub, ← map_sub]
  rcases coverPool (h 1) (h 2) (h 3) (h 4) (h 5) with hh | hh | hh | hh
  · exact .inl ⟨mem_shape _ hh.1, mem_shape _ hh.2⟩
  · exact .inr (.inl (mem_shape _ hh))
  · exact .inr (.inr (.inl (mem_shape _ hh)))
  · exact .inr (.inr (.inr (mem_shape _ hh)))

/-- A fixed finite site set containing test layout support,
with a coarse width bound. -/
def cloud : Finset Plane :=
  {u t.η, plus, minus} + {0, -t.d, -t.e}

lemma cloud_width : width t.cloud ≤ 20 := by
  have ha : ‖t.a‖ ≤ 2 := by
    rw [t.norm_a]
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [t.pos, t.small]
  have hb : ‖t.b‖ ≤ 2 := by rwa [t.norm_b, ← t.norm_a]
  have hd : ‖t.d‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [norm_add_le t.a t.a])
  have he : ‖t.e‖ ≤ 6 := (norm_add_le _ _).trans (by linarith [norm_add_le t.a t.b])
  have hc : t.e - t.d = t.c := by unfold e d c; abel
  rw [cloud, width_add (by simp) (by simp), t.first_width, width_triangle]
  simp only [perim3, dist_eq_norm, neg_sub_neg, hc]
  simp [norm_c]
  linarith

lemma supp_cloud : t.sites.supp ⊆ t.cloud := by
  let L : Finset Plane := {u t.η, plus, minus}
  have incl {s : Plane} (hs : s ∈ L) : s ∈ t.cloud :=
    Finset.mem_add.mpr ⟨_, hs, 0, by simp, add_zero _⟩
  rintro s ⟨x, y, h⟩
  change s ∈ t.cloud
  by_contra hs
  apply h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> intro e <;> exfalso <;> subst s <;> apply hs
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · exact incl (by simp [L])
  · rw [t.v_eq, sub_eq_add_neg]
    exact Finset.add_mem_add (by simp) (by simp)
  · rw [t.w_eq, sub_eq_add_neg]
    exact Finset.add_mem_add (by simp) (by simp)

end Test

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
