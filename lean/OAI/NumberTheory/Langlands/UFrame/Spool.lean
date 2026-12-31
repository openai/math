module

public import OAI.NumberTheory.Langlands.Low.Covers
public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.LocalRecipe.ZoomFun
public import OAI.NumberTheory.Langlands.UFrame.Repeat
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Spooling a window supply
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped Ac

namespace UFrame

open CategoryTheory.Langlands

open Filter

universe u v w

variable {I : Type u} (U : UFrame I)
variable {C : Ac.{v}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]
variable {K : Ac.{w}} [Tensor K]
variable (e : Eval C) (S : SpoolData K) (F : TFun K (FB C))

/-- Read one stage of the supply (precompose by spool evaluation; like
`TFun.seq` but preserving the constraints definitionally). As `afterEval`
in `SpoolMap`, specialized here for convenience and fewer imports. -/
@[instance_reducible]
def lowSingle (i : I) : TFun (U.spool (fun _ => S)) (FB C) where
  toAF := (U.spoolEval (fun _ => S) i).toAF.seq F.toAF
  mul X Y := F.mul (X.1 i) (Y.1 i)
  unit := F.unit
  mul_nat f g := F.mul_nat ((U.spoolEval _ i).map f) ((U.spoolEval _ i).map g)
  assoc X Y Z := F.assoc (X.1 i) (Y.1 i) (Z.1 i)
  braid X Y := F.braid (X.1 i) (Y.1 i)
  lunit X := F.lunit (X.1 i)
  runit X := F.runit (X.1 i)

variable (h : ∀ X, evlen e (win 1 (F X)) = S.mass X)

include h in
theorem lowZoomOK (X : U.spool (fun _ => S)) :
    (U.repeating (Measure.dirac e)).ZoomOK (fun i => F (X.1 i)) := by
  obtain ⟨c, hc⟩ := X.2
  refine ⟨c, hc.mono fun i hi => ?_⟩
  change ∀ᵐ z ∂Measure.dirac e, _
  simpa [h] using hi

variable [Serre.Available.{max u v}] [LocalLimitsKit.{u,v}]

/-- Spool the supply at a fixed evaluation. Definitionally:
* `(win d (lowSpool .. X)).rep i` is `win d (F (X.1 i))`;
* on morphisms, unit and tensor constraints: `win d` of each such arrow is
  `plan.map` of applying `win d` to the corresponding arrow stagewise. -/
@[instance_reducible]
def lowSpool : TFun (U.spool (fun _ => S)) (FB (U.evalLimit e)) :=
  (U.repeating (Measure.dirac e)).zoomFromT
    (U.lowSingle S F) (U.lowZoomOK e S F h)

theorem lowSpool_congr_ae {X Y : U.spool (fun _ => S)} {f g : Mor X Y}
    (hg : ∀ᶠ i in U.f,
      (U.spoolEval (fun _ => S) i).map f = (U.spoolEval (fun _ => S) i).map g) :
    (U.lowSpool e S F h).map f = (U.lowSpool e S F h).map g :=
  (U.repeating (Measure.dirac e)).zoomMap_congr_ae
    (U.lowZoomOK e S F h X) (U.lowZoomOK e S F h Y)
    _ _ (hg.mono (fun _ k => congrArg F.map k))

theorem len_lowSpool (X : U.spool (fun _ => S)) :
    len _ (win 1 (U.lowSpool e S F h X)) = (U.spoolMass (fun _ => S)).mass X := by
  apply tendsto_nhds_unique ((U.repeating (Measure.dirac e)).tendsto_zoom_rank _
    (U.lowZoomOK e S F h X))
  apply (U.tendsto_spoolMass (fun _ => S) X).congr
  intro i
  change _ = ∫ z, _ ∂Measure.dirac e
  rw [integral_dirac, h]

/-- Cover any window cut on the spooled functor after battery amplification.
Obtain a stagewise arrow presenting the cut, cover its image at each stage,
then spool the covering arrows. Because the cover uses the same mass, both
the new wires and the auxiliary batteries have the required boundedness. -/
theorem lowSpool_covers (cov : Low.Covers F.toAF S.mass) :
    Low.Covers (U.lowSpool e S F h).toAF (U.spoolMass (fun _ => S)).mass := by
  intro d X p
  let R := U.repeating (Measure.dirac e)
  let P := R.plan
  let σ := fun _ : I => S
  let w (Y : U.spool σ) : P.cat := win d (U.lowSpool e S F h Y)
  change Sb (w X) at p
  -- Represent p by the image of the limit of some stage arrows.
  obtain ⟨W, s, f, hs, hf⟩ := P.roof p.incl
  have rp : (P.map W (w X) f).range = p := by
    rw [← hf, hs.epic.range_seq, Sb.range_incl]
  choose y b hy hb g hg using (fun i => cov d (X.1 i) (f i).range)
  let Y : U.spool σ := ⟨y, by
    obtain ⟨c, hc⟩ := X.2
    exact ⟨c, hc.mono (fun i t => (hy i).le.trans t)⟩⟩
  let E : U.spool σ := ⟨b, 1, Eventually.of_forall (fun i => (hb i).le)⟩
  let ok := U.lowZoomOK e S F h
  refine ⟨Y, E, ?_, ?_, R.zoomToTensor (ok X) (ok E) (ok Y) g, ?_⟩
  · exact congrArg (limUnder U.f) (funext hy)
  · exact (tendsto_const_nhds.congr (fun i => (hb i).symm)).limUnder_eq
  · change (P.map (w Y) (w X ⊗ₒ w E) (fun i => (win d).map (g i))).range =
      p.tensor (⊤ : Sb (w E))
    rw [← rp, ← Mor.range_aid, ← Mor.range_tensor, ← P.map_aid, ← P.map_tensor,
      ← P.sub_range, ← P.sub_range]
    refine P.sub_congr _ (fun i => ?_)
    erw [Mor.range_tensor, Mor.range_aid]
    exact hg i

end UFrame

end OAI.NumberTheory.Langlands
