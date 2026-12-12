module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Metric geometry and star neighborhoods: interface

For Arcs.S. Surface definitions in Defs. Flat geometry statement `[Geometry]` includes
`[LengthGeometry]`, `[PathGeometry]`, `[StarGeometry]`. Exported lemma aliases, e.g.
`α.exists_length_split`. Proofs will follow separately in assembly node.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Topology Filter Set MeasureTheory
open Curves (πpath)
open scoped unitInterval

/-- Radial dilation factor on the root-plane disk. -/
def Profile.shrink (B : Profile) (x : B.X) (t : ℝ) : ℝ :=
  t ^ (1 / (B.k x : ℝ))

open Raw
namespace Raw
variable {B : Profile} (α : Raw B) {x y : B.X}

/-- Distance from marks. -/
def clearance (x : B.X) : ℝ := ⨅ y : B.marks,
  α.d x y

def uniformizer (x : B.X) : OpenPartialHomeomorph B.X ℂ :=
  (α.isForm x).choose

lemma centered_uniformizer (x : B.X) : Centered B α.c x (α.uniformizer x) :=
  (α.isForm x).choose_spec

/-- Straight ray filled to its endpoint. The link parameter w remembers the sheet. -/
structure Ray (w : ℂ) (p : Path x y) : Prop where
  straight : α.Straight p
  ev : α.c.ev (.mk p) = w ^ B.k x
  internal : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks
  germ : ∀ᶠ t : I in 𝓝 0, α.uniformizer x (p t) = B.shrink x t • w

/-- Root-plane radial star region, including first hits of marks. -/
def Reach (x : B.X) : Set ℂ :=
  {w | w = 0 ∨ ∃ (y : B.X) (p : Path x y), α.Ray w p}

open scoped Classical in
/-- The radial star map, inverse to development with branch registered.
Relevant on Reach. -/
def star (x : B.X) (w : ℂ) : B.X :=
  if h : ∃ y, ∃ p : Path x y, α.Ray w p then h.choose else x

end Raw

/-- Basic flat metric. -/
class LengthGeometry : Prop where
  length_nonneg {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) : 0 ≤ α.length p
  length_cast {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) {x' y'} (hx : x' = x) (hy : y' = y) :
    α.length (p.cast hx hy) = α.length p
  length_refl {B : Profile} (α : Raw B) (x : B.X) : α.length (.refl x) = 0
  length_symm {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) : α.length p.symm = α.length p
  length_trans {B : Profile} (α : Raw B) {x y z : B.X} (p : πpath x y) (q : πpath y z) :
    α.length (p.trans q) ≤ α.length p + α.length q
  norm_ev_le_length {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) : ‖α.c.ev p‖ ≤ α.length p
  d_le_length {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) : α.d x y ≤ α.length p
  length_le {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y} {a} (h : α.Cost p a) : α.length (.mk p) ≤ a
  length_subpath_le {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y} {a} (h : α.Cost p a) (t u : I) :
    α.length (.mk (p.subpath t u)) ≤ a * dist t u
  d_nonneg {B : Profile} (α : Raw B) (x y : B.X) : 0 ≤ α.d x y
  d_self {B : Profile} (α : Raw B) (x : B.X) : α.d x x = 0
  d_comm {B : Profile} (α : Raw B) (x y : B.X) : α.d x y = α.d y x
  d_triangle {B : Profile} (α : Raw B) (x y z : B.X) : α.d x z ≤ α.d x y + α.d y z
  d_eq_zero {B : Profile} (α : Raw B) {x y : B.X} : α.d x y = 0 ↔ x = y
  nhds_d {B : Profile} (α : Raw B) (x : B.X) : (𝓝 x).HasBasis (0 < ·) fun r => {y | α.d x y < r}
  /-- Small paths starting at a fixed point. -/
  locally_length {B : Profile} (α : Raw B) (x : B.X) :
    ∃ U ∈ 𝓝 x, ∀ ⦃y⦄ (p : Path x y), range p ⊆ U →
      α.length (.mk p) = ‖α.c.ev (.mk p)‖
  /-- Arbitrary small paths near a regular point. -/
  locally_length_reg {B : Profile} (α : Raw B) {x : B.X} (hx : x ∉ B.marks) :
    ∃ U ∈ 𝓝 x, ∀ ⦃y z : B.X⦄ (p : Path y z), range p ⊆ U →
      α.length (.mk p) = ‖α.c.ev (.mk p)‖
  cost_iff {B : Profile} (α : Raw B) {x y : B.X} (p : Path x y) (a : ℝ) :
    α.Cost p a ↔ ∀ t u, α.d (p t) (p u) ≤ a * dist t u

namespace Raw
export LengthGeometry (
  length_nonneg
  length_cast
  length_refl
  length_symm
  length_trans
  norm_ev_le_length
  d_le_length
  length_le
  length_subpath_le
  d_nonneg
  d_self
  d_comm
  d_triangle
  d_eq_zero
  nhds_d
  locally_length
  locally_length_reg
  cost_iff)
end Raw

/-- The flat metric. Use `letI := α.metricSpace`. Distance definitionally α.d. -/
abbrev Raw.metricSpace [LengthGeometry] {B : Profile} (α : Raw B) : MetricSpace B.X :=
  .ofDistTopology α.d α.d_self α.d_comm α.d_triangle (by
    intro s
    rw [isOpen_iff_mem_nhds]
    exact forall₂_congr fun x _ => (α.nhds_d x).mem_iff.trans (by simp [subset_def]))
    (fun _ _ => α.d_eq_zero.mp)

/-- Geodesics and systole. -/
class PathGeometry : Prop extends LengthGeometry where
  exists_length {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) :
    ∃ q, Path.Homotopic.Quotient.mk q = p ∧ α.Cost q (α.length p)
  exists_d {B : Profile} (α : Raw B) (x y : B.X) : ∃ p : πpath x y, α.length p = α.d x y
  length_eq_zero {B : Profile} (α : Raw B) {x : B.X} (p : πpath x x) : α.length p = 0 ↔ p = .refl x
  finite_length_le {B : Profile} (α : Raw B) (x y : B.X) (r : ℝ) : {p : πpath x y | α.length p ≤ r}.Finite
  exists_length_split {B : Profile} (α : Raw B) {x y : B.X} (p : πpath x y) {a} (ha : 0 ≤ a) (hle : a ≤ α.length p) :
    ∃ (z : B.X) (q : πpath x z) (r : πpath z y),
      q.trans r = p ∧ α.length q = a ∧ α.length r = α.length p - a

  length_straight {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y} (h : α.Straight p) :
    α.length (.mk p) = ‖α.c.ev (.mk p)‖
  straight_symm {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y} (h : α.Straight p) : α.Straight p.symm
  straight_unique {B : Profile} {α : Raw B} {x y z : B.X} {p : Path x y} {q : Path x z}
    (hp : α.Straight p) (hq : α.Straight q)
    (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks)
    (hg : p =ᶠ[𝓝 0] q) : ∀ t, p t = q t
  straight_unique_reg {B : Profile} {α : Raw B} {x y z : B.X} {p : Path x y} {q : Path x z}
    (hp : α.Straight p) (hq : α.Straight q)
    (hi : ∀ t : I, t < 1 → p t ∉ B.marks)
    (he : α.c.ev (.mk p) = α.c.ev (.mk q)) : ∀ t, p t = q t
  straight_of_min {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y}
    (h : α.Cost p (α.length (.mk p)))
    (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks) :
    α.Straight p
  sys_pos {B : Profile} (α : Raw B) : 0 < α.sys
  exists_sys {B : Profile} (α : Raw B) :
    ∃ (x y : B.X) (p : Path x y), α.Saddle p ∧ ‖α.c.ev (.mk p)‖ = α.sys
  sys_le {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y} (h : α.Saddle p) : α.sys ≤ ‖α.c.ev (.mk p)‖
  sys_le_length {B : Profile} (α : Raw B) {x y : B.X} (hx : x ∈ B.marks) (hy : y ∈ B.marks)
    {p : πpath x y} (hp : 0 < α.length p) : α.sys ≤ α.length p
  saddle_induction {B : Profile} (α : Raw B) (motive : ∀ {x y : B.X}, x ∈ B.marks → y ∈ B.marks → πpath x y → Prop)
    (refl : ∀ x hx, motive hx hx (.refl x))
    (saddle : ∀ ⦃x y⦄ (p : Path x y) (hp : α.Saddle p),
      motive hp.source hp.target (.mk p))
    (trans : ∀ ⦃x y z⦄ hx hy hz (p : πpath x y) (q : πpath y z),
      α.length (p.trans q) = α.length p + α.length q →
      motive hx hy p → motive hy hz q → motive hx hz (p.trans q)) :
    ∀ ⦃x y⦄ hx hy (p : πpath x y), motive hx hy p
  saddle_symm {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y} (h : α.Saddle p) : α.Saddle p.symm
  /-- If there's a nonconstant marked class, there's a no longer outgoing saddle. -/
  exists_saddle_le {B : Profile} (α : Raw B) {x y : B.X} (hx : x ∈ B.marks) (hy : y ∈ B.marks)
    {p : πpath x y} (hp : 0 < α.length p) :
    ∃ (z : B.X) (q : Path x z), α.Saddle q ∧ ‖α.c.ev (.mk q)‖ ≤ α.length p
  /-- Any pair of short path classes with same endpoints must coincide. -/
  eq_of_length_add_lt {B : Profile} (α : Raw B) {x y : B.X} {p q : πpath x y} (h : α.length p + α.length q < α.sys) :
    p = q

  clearance_le {B : Profile} (α : Raw B) {y : B.X} (x) (hy : y ∈ B.marks) : α.clearance x ≤ α.d x y
  exists_clearance {B : Profile} (α : Raw B) (x : B.X) : ∃ y ∈ B.marks, α.d x y = α.clearance x
  clearance_nonneg {B : Profile} (α : Raw B) (x : B.X) : 0 ≤ α.clearance x
  clearance_pos {B : Profile} (α : Raw B) {x : B.X} (hx : x ∉ B.marks) : 0 < α.clearance x
  clearance_eq_zero {B : Profile} (α : Raw B) {x : B.X} : α.clearance x = 0 ↔ x ∈ B.marks
  continuous_clearance {B : Profile} (α : Raw B) : Continuous α.clearance
  clearance_triangle {B : Profile} (α : Raw B) (x y : B.X) : α.clearance x ≤ α.d x y + α.clearance y
  /-- Running from a regular point to a nearest mark. -/
  straight_nearest {B : Profile} (α : Raw B) {x y : B.X} (hx : x ∉ B.marks) (hy : y ∈ B.marks)
    (h : α.d x y = α.clearance x) :
    ∃ p : Path x y, α.Straight p ∧ ‖α.c.ev (.mk p)‖ = α.d x y ∧
      ∀ t : I, t < 1 → p t ∉ B.marks

namespace Raw
export PathGeometry (
  exists_length
  exists_d
  length_eq_zero
  finite_length_le
  exists_length_split
  length_straight
  straight_symm
  straight_unique
  straight_unique_reg
  straight_of_min
  sys_pos
  exists_sys
  sys_le
  sys_le_length
  saddle_induction
  saddle_symm
  exists_saddle_le
  eq_of_length_add_lt
  clearance_le
  exists_clearance
  clearance_nonneg
  clearance_pos
  clearance_eq_zero
  continuous_clearance
  clearance_triangle
  straight_nearest)
end Raw

/-- Stars and flat disk filling. -/
class StarGeometry : Prop extends PathGeometry where
  ray_of_straight {B : Profile} {α : Raw B} {x y : B.X} {p : Path x y}
    (hp : α.Straight p) (hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks) :
    ∃ w, α.Ray w p
  shorten_ray {B : Profile} {α : Raw B} {x y : B.X} {w} {p : Path x y} (hp : α.Ray w p)
    (t : I) (ht : 0 < t) :
    α.Ray (B.shrink x t • w) ((p.subpath 0 t).cast p.source.symm rfl)
  star_ray {B : Profile} {α : Raw B} {x y : B.X} {w} {p : Path x y} (hp : α.Ray w p) : α.star x w = y
  star_zero {B : Profile} (α : Raw B) (x : B.X) : α.star x 0 = x
  star_ray_shrink {B : Profile} {α : Raw B} {x y : B.X} {w} {p : Path x y} (hp : α.Ray w p) (t : I) :
    α.star x (B.shrink x t • w) = p t
  hit_of_not_reach {B : Profile} {α : Raw B} {x : B.X} {w} (hw : w ∉ α.Reach x) :
    ∃ t : I, 0 < t ∧ t < 1 ∧ ∃ y ∈ B.marks, ∃ p : Path x y, α.Ray (B.shrink x t • w) p
  reach_nhds {B : Profile} {α : Raw B} {x : B.X} {w} (hw : w ∈ α.Reach x) (h : α.star x w ∉ B.marks) :
    α.Reach x ∈ 𝓝 w
  reach_nhds_zero {B : Profile} (α : Raw B) (x : B.X) : α.Reach x ∈ 𝓝 0
  star_germ {B : Profile} (α : Raw B) (x : B.X) : α.star x =ᶠ[𝓝 0] (α.uniformizer x).symm
  continuousOn_star {B : Profile} (α : Raw B) (x : B.X) : ContinuousOn (α.star x) (α.Reach x)
  star_chart {B : Profile} {α : Raw B} {x : B.X} {w} (hw : w ∈ α.Reach x)
    {U : Set B.X} (hU : U ∈ 𝓝 (α.star x w))
    {f} (hf : Primitive α.c U f) :
    ∀ᶠ w' in 𝓝[α.Reach x] w,
      f (α.star x w') - f (α.star x w) = w' ^ B.k x - w ^ B.k x
  star_path {B : Profile} (α : Raw B) {x y : B.X} (a : B.X) (f : I → ℂ)
    (hf : Continuous f) (hr : ∀ t, f t ∈ α.Reach a)
    (p : Path x y) (hp : ∀ t, p t = α.star a (f t)) :
    α.c.ev (.mk p) = f 1 ^ B.k a - f 0 ^ B.k a

  reach_clearance {B : Profile} (α : Raw B) {x : B.X} {w} (hw : ‖w‖ ≤ α.clearance x) :
    w ∈ α.Reach x
  star_notMem_marks {B : Profile} (α : Raw B) {x : B.X} {w} (hw : ‖w‖ < α.clearance x) :
    α.star x w ∉ B.marks
  d_star_le {B : Profile} (α : Raw B) {x : B.X} {w z}
    (hw : ‖w‖ ≤ α.clearance x) (hz : ‖z‖ ≤ α.clearance x) :
    α.d (α.star x w) (α.star x z) ≤ dist w z
  /-- Embedded flat cone ball at a mark or (Euclidean ball) regular point. -/
  centered_ball {B : Profile} (α : Raw B) (x : B.X) {r : ℝ} (hr : 0 < r) (hs : r ≤ α.sys / 2)
    (hc : x ∈ B.marks ∨ r ≤ α.clearance x) :
    ∃ e : OpenPartialHomeomorph B.X ℂ, Centered B α.c x e ∧
      e.source = {y | α.d x y < r} ∧
      e.target = {w | ‖w‖ ^ B.k x < r} ∧
      (∀ y ∈ e.source, ‖e y‖ ^ B.k x = α.d x y) ∧
      EqOn e.symm (α.star x) e.target

  /-- Immersed regular disk: star is a translation locally. -/
  star_local {B : Profile} (α : Raw B) {x : B.X} {w} (hw : ‖w‖ < α.clearance x) :
    ∃ e : OpenPartialHomeomorph B.X ℂ,
      w ∈ e.target ∧ Primitive α.c e.source e ∧
      e.source ⊆ B.marksᶜ ∧ EqOn e.symm (α.star x) e.target

  finite_saddle {B : Profile} (α : Raw B) (x y : B.X) (r : ℝ) :
    {p : Path x y | α.Saddle p ∧ ‖α.c.ev (.mk p)‖ ≤ r}.Finite

namespace Raw
export StarGeometry (
  ray_of_straight
  shorten_ray
  star_ray
  star_zero
  star_ray_shrink
  hit_of_not_reach
  reach_nhds
  reach_nhds_zero
  star_germ
  continuousOn_star
  star_chart
  star_path
  reach_clearance
  star_notMem_marks
  d_star_le
  centered_ball
  star_local
  finite_saddle)
end Raw

/-- Flat area. -/
class AreaGeometry : Prop extends StarGeometry where
  areaMeasure_iff {B : Profile} (α : Raw B) (μ : Measure B.X) : α.AreaMeasure μ ↔ μ = α.vol
  areaMeasure {B : Profile} (α : Raw B) : α.AreaMeasure α.vol
  vol_finite {B : Profile} (α : Raw B) : IsFiniteMeasure α.vol
  vol_openPos {B : Profile} (α : Raw B) : α.vol.IsOpenPosMeasure
  vol_noAtoms {B : Profile} (α : Raw B) : NullSingletonClass α.vol
  area_pos {B : Profile} (α : Raw B) : 0 < α.area
  /-- Change of variables in a uniformizing chart. -/
  vol_uniformizer {B : Profile} (α : Raw B) {x : B.X} {e : OpenPartialHomeomorph B.X ℂ} (he : Centered B α.c x e)
    {s : Set B.X} (hs : s ⊆ e.source) (hm : MeasurableSet s) :
    α.vol s =
      ∫⁻ w in e '' s, ENNReal.ofReal (‖(B.k x : ℂ) * w ^ (B.k x - 1)‖ ^ 2)
  /-- Nonexpanding images don't increase area. -/
  vol_image_le {B : Profile} (α : Raw B) {f : ℂ → B.X} {s : Set ℂ}
    (h : ∀ x ∈ s, ∀ y ∈ s, α.d (f x) (f y) ≤ dist x y) :
    α.vol (f '' s) ≤ volume s
  vol_le_d {B : Profile} (α : Raw B) {β : Raw B} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y, α.d x y ≤ a * β.d x y) (s : Set B.X) :
    α.vol s ≤ ENNReal.ofReal (a ^ 2) * β.vol s
  vol_ball_ge {B : Profile} (α : Raw B) (x : B.X) {r : ℝ} (hr : 0 < r) (hs : r ≤ α.sys / 2) :
    r ^ 2 / 32 ≤ α.vol.real {y | α.d x y < r}

  /-- A uniform lower bound on maximal clearance, including in thin parts. -/
  exists_clearance_uniform {B : Profile} :
    ∃ c : ℝ, 0 < c ∧ ∀ α : Raw B, α.area = 1 → ∃ x, c ≤ α.clearance x

namespace Raw
export AreaGeometry (
  areaMeasure_iff
  areaMeasure
  vol_finite
  vol_openPos
  vol_noAtoms
  area_pos
  vol_uniformizer
  vol_image_le
  vol_le_d
  vol_ball_ge
  exists_clearance_uniform)
end Raw

/-- Flat geometry main node: includes Lipschitz bounds and local uniqueness
of near forms with equal relative periods. -/
class Geometry : Prop extends AreaGeometry where
  /-- Loop group finitely generated. -/
  fg_loop {B : Profile} (α : Raw B) (x : B.X) :
    ∃ s : Set (πpath x x), s.Finite ∧ ∀ P : πpath x x → Prop, (∀ p ∈ s, P p) →
      (∀ p q, P p → P q → P (p.trans q)) → ∀ p, P p
  lip_of_local {B : Profile} (α : Raw B) {A : Type} [SeminormedAddCommGroup A]
    {f : Cocycle B.X A} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ ⦃y⦄ (p : Path x y), range p ⊆ U →
      ‖f.ev (.mk p)‖ ≤ a * α.length (.mk p)) : α.Lip f a
  period_bound {B : Profile} (α : Raw B) {A : Type} [SeminormedAddCommGroup A] (v : Period B A) :
    ∃ a : ℝ, 0 ≤ a ∧
      ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
        ‖v.ev hx hy p‖ ≤ a * α.length p
  period_bound_of_saddle {B : Profile} (α : Raw B) {A : Type} [SeminormedAddCommGroup A] {v : Period B A} {a : ℝ}
    (h : ∀ ⦃x y⦄ (p : Path x y) (hp : α.Saddle p),
      ‖v.ev hp.source hp.target (.mk p)‖ ≤ a * ‖α.c.ev (.mk p)‖) :
    ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
      ‖v.ev hx hy p‖ ≤ a * α.length p

  close_nonneg {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) : 0 ≤ a
  close_refl {B : Profile} (α : Raw B) : α.Close α 0
  close_mono {B : Profile} {α : Raw B} {β : Raw B} {a b} (h : α.Close β a) (hab : a ≤ b) : α.Close β b
  close_trans {B : Profile} {α : Raw B} {β γ : Raw B} {a b} (h : α.Close β a) (k : β.Close γ b) :
    α.Close γ (a + b * (1 + a))
  close_symm {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) (ha : a < 1) :
    β.Close α (a / (1 - a))
  length_le_close {B : Profile} {α : Raw B} {x y : B.X} {β : Raw B} {a} (h : α.Close β a) (p : πpath x y) :
    β.length p ≤ (1 + a) * α.length p
  length_ge_close {B : Profile} {α : Raw B} {x y : B.X} {β : Raw B} {a} (h : α.Close β a) (p : πpath x y) :
    (1 - a) * α.length p ≤ β.length p
  d_le_close {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) (x y) :
    β.d x y ≤ (1 + a) * α.d x y
  d_ge_close {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) (x y) :
    (1 - a) * α.d x y ≤ β.d x y
  sys_le_close {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) :
    β.sys ≤ (1 + a) * α.sys
  sys_ge_close {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) :
    (1 - a) * α.sys ≤ β.sys
  area_le_close {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) :
    β.area ≤ (1 + a) ^ 2 * α.area
  area_ge_close {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) (ha : a ≤ 1) :
    (1 - a) ^ 2 * α.area ≤ β.area
  local_uniqueness {B : Profile} {α : Raw B} {β : Raw B} {a} (h : α.Close β a) (ha : a ≤ 1 / 4)
    (hp : β.period = α.period) :
    ∃ e : Remark B, e.Neutral ∧ e.Sends β α

namespace Raw
export Geometry (
  fg_loop
  lip_of_local
  period_bound
  period_bound_of_saddle
  close_nonneg
  close_refl
  close_mono
  close_trans
  close_symm
  length_le_close
  length_ge_close
  d_le_close
  d_ge_close
  sys_le_close
  sys_ge_close
  area_le_close
  area_ge_close
  local_uniqueness)
end Raw

attribute [instance] AreaGeometry.vol_finite AreaGeometry.vol_noAtoms AreaGeometry.vol_openPos

end OAI.NumberTheory.Transcendence.Arcs.Surface
