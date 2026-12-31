module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowScores

/-!
# Signature laws for generic arrows, common part

`Scores.Laws` is a class of properties on a single group of arrows.
In addition `Scores.Combo` expresses laws for composition (or ring
multiplication, the opposite of diagrammatic composition).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Filter Topology TimeGroup

variable {G : Ground} {A : Arena G} {M : Type}

/-- Laws within a single group of arrows. Fields also accessible as e.g.
`s.rank_add f g` for `s : Scores A M`. -/
class Laws [AddCommGroup M] (s : Scores A M) : Prop where
  rank_nonneg (f) : 0 ≤ s.rank f
  rank_eq_zero {f} : s.rank f = 0 ↔ f = 0
  rank_neg (f) : s.rank (-f) = s.rank f
  rank_add (f g) : s.rank (f + g) ≤ s.rank f + s.rank g

  clear_zero : s.Clear 0
  rat_neg {f} : s.rat f → s.rat (-f)
  rat_add {f g} : s.rat f → s.rat g → s.rat (f + g)
  height_nonneg {f} : s.rat f → 0 ≤ s.height f
  height_neg {f} : s.rat f → s.height (-f) = s.height f
  height_add {f g} : s.rat f → s.rat g → s.height (f + g) ≤ s.height f + s.height g

  depth_zero (p) : s.depth p 0 = ⊤
  depth_neg (p) {f} : s.rat f → s.depth p (-f) = s.depth p f
  depth_add (p) {f g} : s.rat f → s.rat g →
    min (s.depth p f) (s.depth p g) ≤ s.depth p (f + g)
  clear_strict {f} : s.Clear f → s.Strict f

  tan_clear (p) {f} : s.Clear f → s.tan p f = f
  clear_tan {p f} : s.StrictAt p f → s.Clear (s.tan p f)
  tan_add {p f g} : s.StrictAt p f → s.StrictAt p g →
    s.tan p (f + g) = s.tan p f + s.tan p g
  rank_tan {p f} : s.StrictAt p f → s.rank (s.tan p f) = s.q p 0 f
  q_nonneg {p} (d) {f} : s.StrictAt p f → 0 ≤ s.q p d f
  q_mono {p d e f} : s.StrictAt p f → d ≤ e → s.q p d f ≤ s.q p e f
  q_le {p} (d) {f} : s.StrictAt p f → s.q p d f ≤ s.rank f
  q_neg {p} (d) {f} : s.StrictAt p f → s.q p d (-f) = s.q p d f
  q_add {p} (d) {f g} : s.StrictAt p f → s.StrictAt p g →
    s.q p d (f + g) ≤ s.q p d f + s.q p d g
  q_zero_iff {p d f} : s.StrictAt p f → 0 < d → (s.q p d f = 0 ↔ d ≤ s.depth p f)
  q_of_nonpos {p d f} : s.StrictAt p f → d ≤ 0 → s.q p d f = s.q p 0 f

  rat_tr (z) {f} : s.rat f → s.rat (s.tr z f)
  rank_tr (z) {f} : s.rat f → s.rank (s.tr z f) = s.rank f
  height_tr (z) {f} : s.rat f → s.height (s.tr z f) = scale z * s.height f
  depth_tr (p z) {f} : s.rat f → s.depth p (s.tr z f) = ↑(scale z) * s.depth (z • p) f
  tr_one {f} : s.rat f → s.tr 1 f = f
  tr_mul (z w) {f} : s.rat f → s.tr (z * w) f = s.tr w (s.tr z f)
  tr_add (z) {f g} : s.rat f → s.rat g → s.tr z (f + g) = s.tr z f + s.tr z g
  tr_clear (z) {f} : s.Clear f → s.tr z f = f
  tan_tr (p z) {f} : s.StrictAt (z • p) f → s.tan p (s.tr z f) = s.tan (z • p) f
  q_tr (p z d) {f} : s.StrictAt (z • p) f →
    s.q p (scale z * d) (s.tr z f) = s.q (z • p) d f

  tendsto_tr {f} : s.rat f → Tendsto (fun z => s.rank (s.tr z f - f)) (𝓝 1) (𝓝 0)
  continuous_q0 {f} : s.Strict f → Continuous (fun p => s.q p 0 f)
  continuous_q {f} : s.Strict f →
    Continuous (fun p : G.Pt × ℝ => s.q (A.inc p.1) p.2 f)

export Laws (rank_nonneg rank_eq_zero rank_neg rank_add clear_zero rat_neg rat_add height_nonneg
  height_neg height_add depth_zero depth_neg depth_add clear_strict tan_clear clear_tan tan_add
  rank_tan q_nonneg q_mono q_le q_neg q_add q_zero_iff q_of_nonpos rat_tr rank_tr height_tr
  depth_tr tr_one tr_mul tr_add tr_clear tan_tr q_tr tendsto_tr continuous_q0
  continuous_q)

variable {N L : Type}

/-- Laws for composition or multiplication. -/
structure Combo (s : Scores A M) (t : Scores A N) (u : Scores A L)
    (c : M → N → L) : Prop where
  rat {f g} : s.rat f → t.rat g → u.rat (c f g)
  rank_left (f g) : u.rank (c f g) ≤ s.rank f
  rank_right (f g) : u.rank (c f g) ≤ t.rank g
  height {f g} : s.rat f → t.rat g → u.height (c f g) ≤ s.height f + t.height g
  depth (p) {f g} : s.rat f → t.rat g → s.depth p f + t.depth p g ≤ u.depth p (c f g)
  tr (z) {f g} : s.rat f → t.rat g → u.tr z (c f g) = c (s.tr z f) (t.tr z g)
  tan {p f g} : s.StrictAt p f → t.StrictAt p g →
    u.tan p (c f g) = c (s.tan p f) (t.tan p g)
  q_left {p} (d) {f g} : s.StrictAt p f → t.StrictAt p g → u.q p d (c f g) ≤ s.q p d f
  q_right {p} (d) {f g} : s.StrictAt p f → t.StrictAt p g → u.q p d (c f g) ≤ t.q p d g

/-- Preservation/reflection under amplification, clear isomorphisms,
and passage to the pool. -/
structure Pres (s : Scores A M) (t : Scores A N) (r : ℝ) (i : M → N) : Prop where
  pos : 0 < r
  rank (f) : t.rank (i f) = s.rank f * r
  rat_iff {f} : t.rat (i f) ↔ s.rat f
  height {f} : s.rat f → t.height (i f) = s.height f * r
  depth (p) {f} : s.rat f → t.depth p (i f) = s.depth p f
  tr (z) {f} : s.rat f → t.tr z (i f) = i (s.tr z f)
  tan {p f} : s.StrictAt p f → t.tan p (i f) = i (s.tan p f)
  q {p} (d) {f} : s.StrictAt p f → t.q p d (i f) = s.q p d f * r


/-- Tensor estimate for arrows on independent factors; q formula
of fc:stack:reduced. Composition, rationality & strictness of
`h` kept separate. -/
structure TensorPair (s : Scores A M) (t : Scores A N) (u : Scores A L)
    (f : M) (g : N) (h : L) : Prop where
  rank : u.rank h = s.rank f * t.rank g
  depth (p) : s.rat f → t.rat g → s.depth p f ≠ ⊥ → t.depth p g ≠ ⊥ →
    u.depth p h = s.depth p f + t.depth p g
  q {p d e} : s.StrictAt p f → t.StrictAt p g → 0 < d → 0 < e →
    s.q p d f * t.q p e g ≤ u.q p (d + e) h

/-- Rationality and height of the inverse and its pole test
(fc:stack:prefix). Also record the tangent criterion. -/
structure Inverse (s : Scores A M) (t : Scores A N)
    (f : M) (g : N) : Prop where
  rat : s.rat f → t.rat g
  height : s.rat f → t.height g = s.height f
  strictAt {p} : s.StrictAt p f → (t.StrictAt p g ↔ s.q p 0 f = s.rank f)
  pole {p d} : s.StrictAt p f → 0 ≤ d → (-↑(d : ℝ) ≤ t.depth p g ↔
    ∀ e, d ≤ e → e * (s.rank f - s.q p e f) = d * (s.rank f - s.q p d f))

