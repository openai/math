module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Gluing.CuspGeometry
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.LipschitzGluing
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspParameter


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal UpperHalfPlane Real

universe u

open Function.Periodic
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups

variable {R : LevelThreeModel} {r : Roof R.p} (s : LevelThreeCuspData R r)
  {H M : ℝ}

variable {X : Type u}

open scoped Classical in
def join (H : ℝ) (f : r.cap.X → X) (g : s.I → ℂ → X) (x : r.cap.X) : X :=
  if h : ∃ i, x ∈ hood s i H then g h.choose ((s.c h.choose).symm x)
  else f x

lemma join_core [Triad] (hh : 1 ≤ H) {x} (hx : x ∈ ridge r H) (f : r.cap.X → X) (g) :
    join s H f g x = f x := by
  unfold join
  split
  · rename_i h
    obtain ⟨i, hi⟩ := h
    exact (hood_off s hh i hi hx).elim
  · rfl

lemma join_hood (hh : 1 ≤ H) (i : s.I) {z} (hz : z ∈ disc s i H)
    (f : r.cap.X → X) (g) : join s H f g (s.c i z) = g i z := by
  have h : s.c i z ∈ hood s i H := ⟨_, hz, rfl⟩
  have hex : ∃ j, s.c i z ∈ hood s j H := ⟨_, h⟩
  rw [join, dite_eq_left hex, hood_unique s hh hex.choose_spec h,
    (s.c i).left_inv (disc_source s hh i hz)]

variable [MetricSpace X]

structure Leg (p : ℝ → X) (a b v : ℝ) : Prop where
  le : a ≤ b
  nonneg : 0 ≤ v
  uniform : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist (p x) (p y) = v * |x - y|

structure ControlledGateLaws (H a b : ℝ) (D : Type) (X : Type u) [MetricSpace X] where
  high : 1 ≤ H
  a0 : 0 ≤ a
  ab : a ≤ b
  root : D → X
  path : s.I → D → ℝ → X
  v : s.I → D → ℝ
  u : s.I → D → ℝ
  zero : ∀ i d, path i d 0 = root d
  first : ∀ i d, Leg (path i d) 0 a (v i d)
  last : ∀ i d, Leg (path i d) a b (u i d)
  bound : ∃ K : ℝ≥0, ∀ i d, v i d ≤ K ∧ u i d ≤ K

/-! Clock on a disk. -/

def tick (H b : ℝ) (i : s.I) (z : ℂ) : ℝ :=
  if z = 0 then b else min (altitude s i z - H) b

variable {a b : ℝ}

lemma tick_mem (hb : 0 ≤ b) (i : s.I) {z : ℂ} (hz : z ∈ disc s i H) :
    tick s H b i z ∈ Icc 0 b := by
  unfold tick
  split
  · exact ⟨hb, le_rfl⟩
  rename_i hn
  exact ⟨le_min (sub_nonneg.mpr ((altitude_iff s i hn).mp hz).le) hb, min_le_right ..⟩

lemma tick_late (i : s.I) {z : ℂ} (hz : z ∈ disc s i (H + b)) : tick s H b i z = b := by
  unfold tick
  split
  · rfl
  rename_i hn
  exact min_eq_right (by linarith [(altitude_iff s i hn).mp hz])

namespace ControlledGateLaws
variable {s} {D : Type} (g : ControlledGateLaws s H a b D X)

include g in
lemma b0 : 0 ≤ b := g.a0.trans g.ab

def field (d : D) : r.cap.X → X :=
  join s H (fun _ ↦ g.root d) (fun i z ↦ g.path i d (tick s H b i z))

lemma reach (d : D) (i : s.I) {z} (hz : z ∈ disc s i H) :
    g.field d (s.c i z) = g.path i d (tick s H b i z) :=
  join_hood s g.high i hz (fun _ ↦ g.root d) (fun i z ↦ g.path i d (tick s H b i z))

lemma late (d : D) (i : s.I) {z} (hz : z ∈ disc s i (H + b)) :
    g.field d (s.c i z) = g.path i d b := by
  rw [g.reach _ _ (disc_mono s i (le_add_of_nonneg_right g.b0) hz), tick_late s i hz]

variable [Triad]

lemma core (d : D) {x} (hx : x ∈ ridge r H) :
    g.field d x = g.root d := join_core s g.high hx (fun _ ↦ g.root d) _

lemma side (d : D) (i : s.I) {z : ℂ} (hz' : H ≤ z.im) :
    g.field d (vane s i z) = g.path i d (min (z.im - H) b) := by
  let τ : ℍ := ⟨z, zero_lt_one.trans_le (g.high.trans hz')⟩
  change g.field d (vane s i τ) = g.path i d (min (τ.im - H) b)
  have hz : H ≤ τ.im := hz'
  rcases hz.eq_or_lt with he | lt
  · rw [g.core d ((ridge_vane s i (g.high.trans hz)).mpr he.ge),
      ← he, sub_self, min_eq_left g.b0, g.zero]
  · rw [← param s i (g.high.trans_lt lt), g.reach _ _ (q_disc s i lt),
      tick, ite_eq_right (qParam_ne_zero _), altitude_q]

lemma every (d : D) (P : X → Prop) (h : P (g.root d))
    (hp : ∀ i t, t ∈ Icc 0 b → P (g.path i d t)) (x : r.cap.X) :
    P (g.field d x) := by
  by_cases hx : x ∈ ridge r H
  · rwa [g.core _ hx]
  obtain ⟨i,z,hz,rfl⟩ := on_hood s g.high hx
  rw [g.reach _ _ hz]
  exact hp i _ (tick_mem s g.b0 i hz)

omit [Triad] in
private lemma leg_lip {p : ℝ → X} {u v c} (h : Leg p u v c) {K : ℝ≥0} (le : c ≤ K) :
    LipschitzOnWith K p (Icc u v) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [h.uniform x hx y hy, Real.dist_eq]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

omit [Triad] in
private lemma path_lip : ∃ K, ∀ i d, LipschitzOnWith K (g.path i d) (Icc 0 b) := by
  obtain ⟨K,hK⟩ := g.bound
  let P : Bool → Set ℝ := fun
    | false => Icc 0 a
    | true => Icc a b
  refine ⟨K, fun i d ↦ MetricMesh.lipschitzOnWith_of_pieces (convex_Icc 0 b)
    P (by rintro (_|_) <;> exact isClosed_Icc) ?_ ?_⟩
  · intro x hx
    rcases le_total x a with le|le
    · exact ⟨false,hx.1,le⟩
    · exact ⟨true,le,hx.2⟩
  · rintro (_|_)
    · exact (leg_lip (g.first i d) (hK i d).1).mono inter_subset_right
    · exact (leg_lip (g.last i d) (hK i d).2).mono inter_subset_right

lemma even : EvenLip g.field := by
  refine Span.even (s := s) ⟨?_, ?_, ?_⟩ g.high
  · intro z hz
    exact ⟨_, univ_mem, 0, fun d ↦ on_congr
      (LipschitzWith.const (g.root d)).lipschitzOnWith (fun _ hx ↦ g.core d hx.2)⟩
  · intro i z hz
    obtain ⟨K,hK⟩ := g.path_lip
    let t := fun w : ℂ ↦ min (w.im - H) b
    obtain ⟨L,hL⟩ : ∃ L, LipschitzWith L t := ⟨_,
      (Complex.imCLM.lipschitzWith.sub (LipschitzWith.const H)).min (LipschitzWith.const b)⟩
    refine ⟨_, univ_mem, K * L, fun d ↦ on_congr
      ((hK i d).comp hL.lipschitzOnWith ?_) (fun _ hx ↦ g.side d i hx.2)⟩
    exact fun _ hx ↦ ⟨le_min (sub_nonneg.mpr hx.2) g.b0, min_le_right ..⟩
  · intro i
    exact ⟨disc s i (H + b), ball_mem_nhds _ (cuspRadius_pos ..), 0,
      fun d ↦ on_congr (LipschitzWith.const (g.path i d b)).lipschitzOnWith
        (fun _ hx ↦ g.late d i hx)⟩

end ControlledGateLaws

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.EnergyGluing
