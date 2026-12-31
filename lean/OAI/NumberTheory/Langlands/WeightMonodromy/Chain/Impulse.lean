module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Images
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Construct

/-!
# Impulse by the stage comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open Analysis.Langlands

open _root_.MeasureTheory Square MT Set
open Bose
open scoped RealInnerProductSpace

open EN Thread Filter Topology

lemma Job.kick_ge (J : Job) (a : ℝ) :
    ((2 - 1000 * J.ε) * (J.b ^ 2 * J.area)) * a^2 ≤ J.kick a / Square.area := by
  have e : 2 - 1000 * J.ε ≤ 2 * (1-10*J.ε)^2 * (1-100*J.ε) := by
    linarith only [J.εpos,
      mul_nonneg (sq_nonneg J.ε) (show 0 ≤ 21 - 100*J.ε by linarith [J.tiny])]
  rw [le_div_iff₀ Square.area_pos, Job.kick, Job.T]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e (mul_nonneg (sq_nonneg _) J.area_pos.le)) (sq_nonneg _))
    Square.area_pos.le)
  exact le_of_eq (by ring)

variable {J : Job} {p : ℕ} [Fact p.Prime]

def Bench.cup {B : Bank} {O : Optic B p .zoom} (w : Bench O J) : Cup p J := ⟨w.A,w.wide⟩

namespace Stencil

variable (P : Stencil J)
  {T : Thermal (Cp p)} {G : Geo finiteKit} {C : Thread.Input T G} {Z : Zoom G}
  (w : Bench (zoomOptic C Z) J)

def snapshot (R : ℝ) : State Z.geo w.cup.three :=
  (P.pairHot w R).state ⊗ₑ (w.probe P.padImage).state

variable [Control G] [Split G] [OpticAPI] (r : T.Rated)
include r

lemma rep_source (R) {s} (hs : J.Fit s) :
    Z.ul.Rep (fun i => w.cup.source P C R (Zoom.t i) s) (w.probe (P.hot w R s)).state :=
  (OpticAPI.zoom C r Z).plain_zero w.A _ w.A.proj_lift (J.smoke_tap R s)
    (.of_forall (J.smoke_nonneg R s)) (w.band_mask (P.crest_band hs J.Hpos.le))

lemma rep_wash :
    Z.ul.Rep (fun i => w.cup.wash P C (Zoom.t i)) (w.probe P.padImage).state := by
  have e : P.padImage = P.padImage + slab w.band 0 := by ext; simp [slab]
  rw [e]
  exact (OpticAPI.zoom C r Z).plain_zero w.A _ w.A.proj_lift (IsTap.const 0)
    (.of_forall (fun _ => le_rfl)) (w.band_mask P.pad_band)

lemma rep_snapshot (R) :
    Z.ul.Rep (fun i => w.cup.image P C R (Zoom.t i)) (P.snapshot w R) :=
  ((P.rep_source w r R J.leaf_left.toFit).tens
    (P.rep_source w r R J.leaf_right.toFit)).tens (P.rep_wash w r)

variable [PictureAPI] [FreshAPI] [PanelKick]

lemma kick_snapshot {R} (hR : 0 ≤ R) :
    ((2 - 1000 * J.ε) * (J.b ^ 2 * J.area)) ≤
      EN.displacement w.cup.shear (P.snapshot w R) ^ 2 := by
  have rep := P.rep_snapshot w r R
  have decay : Tendsto Zoom.t Zoom.U.f (𝓝 0) :=
    ((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).mono_left
      UFrame.omega_le_atTop).inv_tendsto_atTop
  apply ge_of_tendsto (((rep.push_const w.cup.shear).dist rep).pow 2)
  filter_upwards [decay.eventually (w.cup.often_small P)] with i hi
  rw [Zoom.scale_D,div_pow, le_div_iff₀ (pow_pos (Zoom.t_pos i) _)]
  exact (J.kick_ge _).trans (w.cup.kick_image P C r hR (Zoom.t_pos i) hi)

set_option backward.isDefEq.respectTransparency.types false in
theorem impulse [InputAPI] [TapAPI (zoomBank (makeBank C) Z)]
    [EmCore (zoomBank (makeBank C) Z).geo] [FiniteAPI (zoomBank (makeBank C) Z).geo] :
    P.bend.Impulse w := by
  have := (OpticAPI.zoom C r Z).ok
  intro R hR
  rw [← P.probe_plus w]
  exact (P.kick_snapshot w r hR).trans (pow_le_pow_left₀ (miss_nonneg ..)
    (P.improves_hot w hR (w.probe P.padImage) w.port) 2)

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
