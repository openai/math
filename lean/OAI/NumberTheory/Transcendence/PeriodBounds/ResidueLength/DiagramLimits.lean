module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.LimitDiagrams
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CircleApproximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PointedUltralimit

/-!
# Developing a Picture by ultralimits

To get general tests it suffices to get approximate distances on
points including coherence on ochre shades. Uses C6 continuity results.
Partly adapted from Schanuel.CAT.Ultralimit (including compact test);
Zoom/purity calculus modified from PeriodBounds.SurfaceEnergy.MeshGluing.DifferentialSampling.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Picture
open OAI.NumberTheory.Transcendence.Schanuel CAT Filter SurfaceEnergy UL
open scoped Topology

variable {J X : Type 1} {Y : J → Type 1} [MetricSpace X] [∀ j, MetricSpace (Y j)]
  [Space X] [WSpace X] [∀ j, Space (Y j)] [∀ j, WSpace (Y j)]
  {u : J → ℝ} {act : ∀ j, C(X, Y j)}

theorem by_ultra {l : Filter J} (hu : ∀ j, 0 < u j)
    (h : ∀ U : Ultrafilter J, U ≤ l → Picture U u act) :
    Picture l u act where
  pos := hu
  near x _ he := mem_iff_ultrafilter.mpr fun _ L => (h _ L).near x he
  disk v _ he := mem_iff_ultrafilter.mpr fun _ L => (h _ L).disk v he
  compact ks _ he := mem_iff_ultrafilter.mpr fun _ L => (h _ L).compact ks he
  dist_lim ha hb := (tendsto_iff_ultrafilter ..).mpr fun _ L =>
    (h _ L).dist_lim (ha.mono_left L) (hb.mono_left L)
  chord_lim ha hb t := (tendsto_iff_ultrafilter ..).mpr fun _ L =>
    (h _ L).chord_lim (ha.mono_left L) (hb.mono_left L) t
  fee_lim p _ _ ha := (tendsto_iff_ultrafilter ..).mpr fun _ L =>
    (h _ L).fee_lim p (fun i => (ha i).mono_left L)

variable [Nonempty X] [DiskSpace X] [CompleteSpace X] [PureSpace X]
  [∀ j, DiskSpace (Y j)] [∀ j, CompleteSpace (Y j)] [∀ j, PureSpace (Y j)]
  [SweepEstimates.{1,1}] [Spring.{1,1}]

theorem develop {l : Filter J} (hu : ∀ j, 0 < u j)
    (hn : ∃ n : J → ℕ, Tendsto n l atTop)
    (hd : ∀ x y, Tendsto (fun j => dist (act j x) (act j y) / u j) l (𝓝 (dist x y)))
    (hq : ∀ x ε, 0 < ε → ∀ᶠ j in l,
      ∀ y, dist (act j y) (act j x) / u j ≤ 3 * dist y x + ε)
    (hs : ∀ p : CircleInterpolant X, TracksLimit l u act (p.shade id) (fun j => p.shade (act j))) :
    Picture l u act := by
  apply by_ultra hu
  intro U L
  obtain ⟨n,hn⟩ := hn
  have : Free U := ⟨n, hn.mono_left L⟩
  have : ∀ j, Fact (0 < (u j)⁻¹) := fun j => ⟨inv_pos.mpr (hu j)⟩
  let z (j) : Y j → Zoom (u j)⁻¹ (Y j) := Zoom.mk
  let b : X := Classical.ofNonempty
  let o (j) := z j (act j b)
  have zd (j) (x y) : dist (z j x) (z j y) = dist x y / u j := (div_eq_inv_mul ..).symm
  have d (x y) : Tendsto (fun j => dist (z j (act j x)) (z j (act j y))) U (𝓝 (dist x y)) := by
    simpa only [zd] using (hd x y).mono_left L
  choose f hf using fun x =>
    show ∃ a : UL U o, Lim (fun j => z j (act j x)) a from (Near.of_tendsto (d x b)).lim
  have fi : Isometry f := .of_dist_eq fun x y =>
    tendsto_nhds_unique ((hf x).dist (hf y)) (d x y)
  have pre {x} {a} : TracksLimit U u act x a ↔ Lim (fun j => z j (a j)) (f x) := by
    constructor
    · intro h
      exact (hf x).congr_dist (h.congr fun _ => (dist_comm ..).trans (zd ..) |>.symm)
    · intro h
      simpa only [TracksLimit, zd, dist_self] using h.dist (hf x)
  have fw : WMap f := CircleInterpolant.wMap fi fun p => by
    apply (pre.mp ((hs p).mono_left L)).unique
    exact (p.shade_lim hf).congr (Eventually.of_forall fun j =>
      (p.map_shade (f := z j) Zoom.wMap_mk (r := (u j)⁻¹) (fun _ _ => rfl) _).symm)
  have drift {a : J → X} {x} (ha : Tendsto a U (𝓝 x)) :
      Lim (fun j => z j (act j (a j))) (f x) := by
    refine pre.mp (tendsto_order.2 ⟨fun _ ht => Eventually.of_forall fun _ =>
      ht.trans_le (div_nonneg dist_nonneg (hu _).le), fun t ht => ?_⟩)
    have e := ha.dist (tendsto_const_nhds (x := x))
    rw [dist_self] at e
    filter_upwards [(hq x _ (half_pos ht)).filter_mono L,
      e.eventually_lt_const (show (0:ℝ) < t/6 by positivity)] with j h g
    apply lt_of_le_of_lt (h (a j))
    linarith
  refine ⟨hu, fun x _ he => (hq x _ he).filter_mono L, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y a c ha hc
    simpa only [zd, fi.dist_eq] using (pre.mp ha).dist (pre.mp hc)
  · intro x y a c ha hc t
    rw [pre, fi.map_chord]
    exact ((pre.mp ha).chord (pre.mp hc) (tendsto_const_nhds (x := t))).congr
      (Eventually.of_forall fun _ => (Zoom.mk_chord ..).symm)
  · intro S _ _ _ _ ι _ P hp x a ha
    have : ∀ j, Nonempty (Y j) := fun j => ⟨act j b⟩
    have : ∀ j, PureSpace (Zoom (u j)⁻¹ (Y j)) := fun j =>
      Spring.pure Zoom.wMap_val (hu j) fun _ _ =>
        (mul_inv_cancel_left₀ (hu j).ne' _).symm
    have r := SweepEstimates.up U o
    have ag : Agrees U o := agrees_free U o
    have := r.pure ag
    have e := r.fee_lim ag hp (a := fun j => z j ∘ a j) (b := f ∘ x) fun i => pre.mp (ha i)
    rw [Spring.scale fw (r := 1) (by simp [fi.dist_eq]) hp, one_pow, one_mul] at e
    refine e.congr fun j => ?_
    rw [Spring.scale (f := z j) Zoom.wMap_mk (r := (u j)⁻¹) (fun _ _ => rfl) hp,
      inv_pow, ← div_eq_inv_mul]
  · intro v ε he
    let w : C(Circle, UL U o) := ⟨f ∘ v, fi.continuous.comp v.continuous⟩
    let a (j) : C(Circle, Zoom (u j)⁻¹ (Y j)) := ⟨_, Zoom.continuous_mk.comp ((act j).comp v).continuous⟩
    have d : LimC (fun j => a j) w := fun _ _ h => drift ((v.continuous.tendsto _).comp h)
    let D := Metric.closedBall (0 : ℂ) 1
    have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
    have g : LimC (fun j (t : D) => z j (act j (CAT.fill v t))) (D.domRestrict (CAT.fill w)) := by
      intro s t h
      rw [Set.domRestrict_apply, ← fw.fill_map v w (fun _ => rfl) t.property]
      exact drift (((continuousOn_fill v).domRestrict.tendsto t).comp h)
    filter_upwards [d.fill.eventually_lt g (r := ε) (by simpa)] with j hj t ht
    rw [← zd, (show WMap (z j) from Zoom.wMap_mk).fill_map ((act j).comp v) (a j) (fun _ => rfl) ht]
    exact hj ⟨t,ht⟩
  · intro s h ε he
    have : CompactSpace s := isCompact_iff_compactSpace.mp h
    suffices ∀ᶠ j in (U : Filter J), ∀ x y : s,
        |dist (act j x) (act j y) / u j - dist (x : X) y| < ε from
      this.mono fun _ g x hx y hy => g ⟨x,hx⟩ ⟨y,hy⟩
    refine compact_test ?_
    intro x a hx
    refine compact_test ?_
    intro y c hy
    have p := (continuous_subtype_val.tendsto a).comp hx
    have q := (continuous_subtype_val.tendsto c).comp hy
    have g := (((drift p).dist (drift q)).sub (p.dist q)).abs
    rw [fi.dist_eq, sub_self, abs_zero] at g
    simp only [zd] at g
    exact g.eventually_lt_const he

end OAI.NumberTheory.Transcendence.PeriodBounds.Picture
