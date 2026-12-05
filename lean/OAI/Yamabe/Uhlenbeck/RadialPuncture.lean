module

public import OAI.Yamabe.Uhlenbeck.CovariantJets
import OAI.Yamabe.Uhlenbeck.RadialSlit
import OAI.Yamabe.Uhlenbeck.JetCalculus
import OAI.Yamabe.Uhlenbeck.RadialEstimates
import OAI.Yamabe.Manifolds.Bundle.RadialGauge
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.BundleTangentFrame

namespace OAI

/-!
# Gauge removability under derivative bounds

Suppose a smooth connection on a punctured ball has all covariant derivatives of curvature
uniformly bounded. Then in some frame the connection extends smoothly to the ball; sections
with the same derivative bounds also extend smoothly in this frame.

Proof: radial gauge from a point away from the puncture. The domain is a slit ball ς,
star-convex. We get uniform ordinary derivative bounds by radial estimates, so the potential
extends smoothly by the slit lemma. We must now extend the frame to the full punctured ball.
Do so via parallel transport from a second center z ∈ ς; on a second slit ball use the unique
answer forced by compatibility with transport on segments emanating from z. It agrees with
the old gauge wherever the entire segment misses the first slit, thus by density on all the
overlap. For this full frame, the remaining conclusions follow by continuity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section
open Set Filter Topology Metric
namespace Yamabe.Uhlenbeck.RadialGauge
open Manifolds
open scoped Yamabe.NormedInstances

variable {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [T2Space G] [CompactSpace G] [FiniteDimensional ℝ (Lie G)]
  {P : Bundle E4 G} {A : Connection E4 G} {s : Set E4}

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ (Lie G)] in
private theorem regularConnection_one (o : IsOpen s) (h : SmoothOn ⊤ A s) : RegularConnection 1 A s := by
  refine ⟨o, Bundle.regularOn_one, fun x hx => ?_⟩
  rw [Bundle.smoothConnectionWithin_one_iff, tangentBundle_self]
  exact h x hx

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ (Lie G)] in
private theorem radial_isRadial (h : RegularConnection P A s) {z : E4} (star : StarConvex ℝ z s) :
    IsRadial P A z (P.radial A z) s := by
  have ud := uniqueDiffOnLeaves_of_isOpen h.op
  refine ⟨h.conn.smoothFrameOn_radial ud (h.pb.of_le le_top) star, fun x hx => ?_⟩
  rw [← Bundle.potentialWithin_of_mem_nhds (h.op.mem_nhds hx)]
  exact h.conn.potentialWithin_radial ud (h.pb.of_le le_top) star le_top hx

private theorem transfer {H : Type} [Group H] {a b c d : H} (h : c = d⁻¹ * a * b⁻¹⁻¹) :
    a * b * c⁻¹ = d := by
  rw [h]; group

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℝ (Lie G)] in
/-- Recover the frame by transport/covariance. -/
private theorem rad_pot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Bundle E G} {A : Connection E G} {s : Set E}
    (op : IsOpen s) (pb : P.RegularOn ⊤ s) (conn : P.SmoothConnectionOn ⊤ A s)
    {g : E → G} (fg : P.SmoothFrameOn ⊤ g s) {a : Connection E G}
    (eq : EqOn (P.potential g A) a s)
    {z y : E} (seg : segment ℝ z y ⊆ s) :
    P.radial A z y * g z * (Bundle.radial 1 a z y)⁻¹ = g y := by
  have hg : P.SmoothBundleMapOn 1 1 g⁻¹ s := (fg.of_le le_top).smoothBundleMapOn.inv
  have e : EqOn a (P.potentialWithin g A s) s := by
    intro x hx
    rw [Bundle.potentialWithin_of_mem_nhds (op.mem_nhds hx), eq hx]
  have hd : Smooth 1 (AffineMap.lineMap (k := ℝ) z y) :=
    (Bundle.radial_smooth z).comp ((smooth_const (y := y)).prodMk smooth_id)
  apply transfer
  simpa only [Bundle.radial, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero,
    Pi.inv_apply] using
    Bundle.parallelTransport_gaugeWithin (uniqueDiffOnLeaves_of_isOpen op) (pb.of_le le_top) Bundle.regularOn_one conn hg e hd.smoothOn
      (fun _ ht => seg (lineMap_mem_segment ℝ z y ht))

omit [CompactSpace G] [FiniteDimensional ℝ (Lie G)] in
/-- Extend an admissible frame from the slit first set to the union. -/
private theorem fill
    (h : RegularConnection P A s)
    {ς t : Set E4} (oς : IsOpen ς) (ot : IsOpen t) (cov : ς ∪ t = s)
    {z : E4} (star : StarConvex ℝ z t)
    (d : s ⊆ closure {y ∈ ς | segment ℝ z y ⊆ ς})
    {g : E4 → G} (fg : P.SmoothFrameOn ⊤ g ς) {a : Connection E4 G}
    (ha : SmoothOn ⊤ a s) (eq : EqOn (P.potential g A) a ς) :
    ∃ f, P.SmoothFrameOn ⊤ f s ∧ EqOn (P.potential f A) a s ∧ EqOn f g ς := by
  classical
  have ςs : ς ⊆ s := cov ▸ subset_union_left
  have ts : t ⊆ s := cov ▸ subset_union_right
  let g' := fun y => P.radial A z y * g z * (Bundle.radial 1 a z y)⁻¹
  have fg' : P.SmoothFrameOn ⊤ g' t := by
    have ht : RegularConnection 1 a t := regularConnection_one ot (ha.mono ts)
    exact ((radial_isRadial (h.mono ot ts) star).frame.mul smoothOn_const).mul
      (Bundle.smoothFrameOn_one.mp (radial_isRadial ht star).frame).ginv
  -- Compatibility on overlap: equality on a dense set suffices since
  -- continuous in local coordinates.
  have agree : EqOn g' g (ς ∩ t) := by
    rintro y ⟨ys, yt⟩
    have hy := d (ςs ys)
    refine mul_left_cancel <| tendsto_nhds_unique_of_frequently_eq
      ((fg' y yt).smoothWithin.continuousWithinAt.continuousAt (ot.mem_nhds yt))
      ((fg y ys).smoothWithin.continuousWithinAt.continuousAt (oς.mem_nhds ys))
      ((mem_closure_iff_frequently.mp hy).mono fun x hx => ?_)
    have hς := h.mono oς ςs
    exact congrArg (_ * ·) (rad_pot oς hς.pb hς.conn fg eq hx.2)
  let f := ς.piecewise g g'
  have fς : EqOn f g ς := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have ft : EqOn f g' t := by
    intro y hy
    by_cases h : y ∈ ς
    · exact (fς h).trans (agree ⟨h, hy⟩).symm
    · exact piecewise_eq_of_notMem _ _ _ h
  have ff : P.SmoothFrameOn ⊤ f s := by
    rw [← cov]
    rintro y (hy | hy)
    · exact ((fg.congr (g := f) fun _ h => fς h).smoothFrameAt (oς.mem_nhds hy)).smoothFrameWithin
    · exact ((fg'.congr (g := f) fun _ h => ft h).smoothFrameAt (ot.mem_nhds hy)).smoothFrameWithin
  refine ⟨f, ff, fun y hy => ?_, fς⟩
  have ny := h.op.mem_nhds hy
  refine tendsto_nhds_unique_of_frequently_eq
    (((h.pot_smooth ff) y hy).continuousWithinAt.continuousAt ny)
    ((ha y hy).continuousWithinAt.continuousAt ny)
    ((mem_closure_iff_frequently.mp (d hy)).mono fun x hx => ?_)
  refine (Bundle.potentialWithin_congr (mem_univ x) ?_ rfl).trans (eq hx.1)
  simpa only [nhdsWithin_univ] using fς.eventuallyEq_of_mem (oς.mem_nhds hx.1)

private theorem slit_bc {r : ℝ} {k : Set E4} {c : E4} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : E4 → V}
    (hd : 3 ≤ Module.finrank ℝ E4)
    (hk : k ⊆ (Submodule.span ℝ {c} : Set E4)) (cv : Convex ℝ (ball (0 : E4) r))
    (oς : IsOpen (ball 0 r \ k))
    (h : UniformDerivatives (pure ()) (fun _ => f) (ball 0 r \ k)) :
    ∃ a, SmoothOn ⊤ a (ball 0 r) ∧ EqOn f a (ball 0 r \ k) := by
  obtain ⟨a, ha, eq⟩ := Slit.extends_smooth hd hk isOpen_ball cv oς
    (eventually_pure.mp h.smooth)
    (fun n => by simpa only [eventually_pure] using h.bound n)
  exact ⟨a, (smoothOn_iff_contDiffOn isOpen_ball).mpr ha, eq⟩

/-- Removable puncture in some gauge, assuming uniform covariant derivative bounds on
curvature. Associated sections subject to the same bounds extend in that gauge. -/
public theorem removable {r : ℝ} (hr : 0 < r)
    (h : RegularConnection P A (ball 0 r \ {0}))
    (hb : CurvatureBounds (pure ()) (fun _ => P) (fun _ => A) (ball 0 r \ {0})) :
    ∃ (g : E4 → G) (a : Connection E4 G),
      P.SmoothFrameOn ⊤ g (ball 0 r \ {0}) ∧ SmoothOn ⊤ a (ball 0 r) ∧
      EqOn (P.potential g A) a (ball 0 r \ {0}) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ρ : G →G (V ≃L[ℝ] V)) {v : E4 → V},
        SmoothSection P ρ v (ball 0 r \ {0}) →
        BoundedCovariantJets (pure ()) (fun _ => P) (fun _ => A) ρ (fun _ => v) (ball 0 r \ {0}) →
        ∃ v', SmoothOn ⊤ v' (ball 0 r) ∧ EqOn (fun x => ρ ((g x)⁻¹) (v x)) v' (ball 0 r \ {0}) := by
  have hd : 3 ≤ Module.finrank ℝ E4 := by simp
  have cv := convex_ball (0 : E4) r
  obtain ⟨c, z, k, t, hk, cov, zς, cς, oς, starς, _, ot, start⟩ :=
    Slit.cover hd isOpen_ball cv ⟨0, mem_ball_self hr⟩
  have ςs : ball 0 r \ k ⊆ ball 0 r \ {0} := cov ▸ subset_union_left
  have d := Slit.segment_dense hd hk isOpen_ball cv zς
  have bς : Bornology.IsBounded (ball 0 r \ k) := isBounded_ball.subset (sdiff_subset (t := k))
  have hς := h.mono oς ςs
  -- The potential in radial gauge on the slit extends by ordinary bounds.
  let g := P.radial A c
  have hg := radial_isRadial hς starς
  have fg := hg.frame
  have hp : ∀ᶠ _ in pure (), RegularConnection P A (ball 0 r \ k) := eventually_pure.mpr hς
  have rp : ∀ᶠ _ in pure (), IsRadial P A c g (ball 0 r \ k) := eventually_pure.mpr hg
  obtain ⟨a, ha, eq⟩ := slit_bc hd hk cv oς
    (uniform_pot (g := fun _ => g) oς bς cς starς hp (hb.mono ςs) rp)
  -- Extend this frame using the other slit set.
  obtain ⟨f, ff, eq', eqf⟩ := fill h oς ot cov start (sdiff_subset.trans d)
    fg (ha.mono sdiff_subset) eq
  refine ⟨f, a, ff, ha, eq', ?_⟩
  -- Fields extend as for the potential, still matching the extended frame by density.
  intro V _ _ _ ρ v hv bv
  obtain ⟨w, hw, eqw⟩ := slit_bc hd hk cv oς
    (uniform_field (g := fun _ => g) oς bς cς starς hp (hb.mono ςs) rp
      (eventually_pure.mpr (hv.mono ςs)) (bv.mono ςs))
  refine ⟨w, hw, fun y hy => ?_⟩
  refine tendsto_nhds_unique_of_frequently_eq
    (((hv.framed_smooth h ff) y hy).continuousWithinAt.continuousAt (h.op.mem_nhds hy))
    ((hw y hy.1).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds hy.1))
    ((mem_closure_iff_frequently.mp (d hy.1)).mono fun x hx => ?_)
  rw [eqf hx.1]
  exact eqw hx.1

end Yamabe.Uhlenbeck.RadialGauge

end

end OAI
