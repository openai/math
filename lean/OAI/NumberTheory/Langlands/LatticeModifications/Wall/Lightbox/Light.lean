module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Gallery
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole
public import OAI.NumberTheory.Langlands.AG.Bright
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.SilkRoom
public import OAI.NumberTheory.Langlands.AG.Wrap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Smaller
public import OAI.NumberTheory.Langlands.AG.Slide.Beam
public import OAI.NumberTheory.Langlands.AG.ChowPoint
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.LatticeModifications.AtStd
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Piazza
import OAI.NumberTheory.Langlands.AG.RefocusProof
import OAI.NumberTheory.Langlands.AG.ShellIce
import OAI.NumberTheory.Langlands.AG.Semantics
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# The smaller-palette application

Use gauge to recognize subbranches in the strip via supports on Packet.
Use standard lattice as center for essentiality.
Use Negative to read off the Mirror.
Thus each subbranch supplies the Piece for `beam`.
-/

@[expose] public section
noncomputable section

/-! ## Change of gauge on the strip -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Langlands

open Set _root_.CategoryTheory Langlands.AG Space

open uBranch

variable {R : Roster} {S : Shape R} {i : R.I}
  (L : SlotLevel (S.profile i).word)

abbrev spineRep : Packet S i L.a ⟶ Strip L :=
  prod.map (taut _ _ (bounded.ι ..)) (𝟙 _)

lemma target_rep (x : (Packet S i L.a).Pt) :
    ptMap (target L) (ptMap (spineRep L) x) = x := by
  rw [← ptMap_comp]
  exact ptMap_id ..

lemma swing [MarkerAPI R.p R.k R.n R.E]
    {t : Set (Strip L).Pt} (h : (hanging L).gd.Stable t) :
    ptMap (target L) ⁻¹' (ptMap (spineRep L) ⁻¹' t) = t := by
  let v := bounded.ι R.p R.k R.σ (S.profile i).word L.a
  have hv : marked.MapsBounded v L.a := fun _ x => x.2
  let g := lowerOver (t' := L.t) (l' := L.l) v le_top le_top
  let f := prod.map g (𝟙 S.auxiliary)
  have surj : Function.Surjective (ptMap f) := by
    intro z
    change z ∈ range (ptMap (prod.map ..))
    rw [(prod.map_fst_pb g _).flip.range_ptMap]
    exact MarkerAPI.surj_full hv L.range _
  ext z
  obtain ⟨x,rfl⟩ := surj z
  induction x using Pt.inductionOn with | point A x p =>
  let a := f.app x
  let b := (mark L).app a
  let j := (pole (m := L.s) hv le_top).app x.1
  let e : (L.world R.p R.k R.σ).arr A :=
    ⟨(j,b.1),pole_src_app (l := ⊤) (m := L.s) hv le_top x.1⟩
  let w : (hanging L).gd.arr A := ⟨(⟨(e,b),rfl⟩,a),rfl⟩
  have exit : (hanging L).gd.tgt.app w = (spineRep L).app ((target L).app a) :=
    Prod.ext (move_pole hv le_top L.range L.room le_top le_top x.1) rfl
  have orbit := h (point w p)
  rw [ptMap_point, ptMap_point, exit] at orbit
  exact orbit.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

/-! ## Center the palette at the standard lattice -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChowModelAPI R.k] [FlatBasic R.k] [SmoothModelAPI R.k] [QPFlatAPI R.k]
  [ChartedAPI R.k] [GrassChowAPI R.k] [ProjB.CellAPI] [TotalChowAPI R.k]
variable {S : Shape R} {i : R.I} (L : SlotLevel (S.profile i).word)

omit [ChowModelAPI R.k] [SmoothModelAPI R.k] [ChartedAPI R.k]
  [GrassChowAPI R.k] [ProjB.CellAPI] [TotalChowAPI R.k] in
private lemma pt_sm : SmoothModel R.p (pt R.k) 0 :=
  BSmooth.smoothModel_pt R.p (BSmooth.iso (𝟙 _))

private lemma jet_center :
    (isoJet.gd R.p R.k R.n R.E L.s).Center (latSpace.stdHom ..) := by
  have hs : 0 < (L.s : ℕ∞) :=
    lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (by positivity) L.range.path)
      ((le_self_add.trans le_self_add).trans L.range.clutch)) L.room.le
  have sq := jetPerf.arrow_square (p := R.p) (k := R.k) (n := R.n) (E := R.E) hs
  have := (isoJet.silk _ _ _ _ L.s sq pt_sm).good
  have chart := (perfectQP_via_model R.p (jetPerf R.p R.k R.n R.E L.s)).charted
  obtain ⟨B,⟨e⟩⟩ := (jet.isAffine R.p R.k R.n R.E L.s).perfection R.p
  have flip : IsPullback e.hom (toPt _) (toPt _) (𝟙 _) := .of_horiz_isIso ⟨rfl⟩
  exact ⟨isoJet.ends_zarSurj,B,_,flip.paste_horiz sq,.of_iso e chart⟩

variable [Grass.API] [Subsingleton R.I] [ChowCharge R.k]
  [WK.StackAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k] [ChargeAPI R.k]
  [GD.GlassAPI R.k] [EssentialAPI R.k]
  [BranchGeometryAPI R.k] [EtaleModelAPI R.k]

lemma bright {Z : Space R.k} {q : Z ⟶ Room L}
    (a : (roomAct L).gd.Action q) (w : palette.Wrap q) :
    BrightSupport R.p (palette.action a Unit).gd (palette.cap q Unit) := by
  let y := latSpace.stdHom R.p R.k R.n R.E
  have smooth := roomSilk L (pb.isPullback _ y) pt_sm
  have := smooth.good
  have := S.neat.perfect
  have : PerfectLocal R.p (pt R.k) :=
    inferInstanceAs (PerfectLocal R.p ((pt R.k).onCore R.p))
  rw [← w.hits]
  exact w.classifier.bright (far L) ((palette.action a Unit).cart.trans
    ((roomAct L).cart.trans (uAtlas.action _ _ _ L.room).cart))
    (w.hits.symm ▸ palette.stable_cap a Unit) (jet_center L)
    (perfectQP_via_model R.p _) smooth

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

/-! ## Apply essential generation to a smaller palette -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open Subpacket locus

variable {R : Roster} {S : Shape R} {i : R.I} (L : SlotLevel (S.profile i).word)
  (W : Subbranch (hanging L)) (w : palette.Wrap W.proj)

private lemma frame_stable (s) :
    (palette.action W.act Unit).gd.Stable (Slide.frame (target L) W.i w.mark s) := by
  have h : W.act.Equivariant (palette.action W.act Unit) (GD.refl _) w.mark := by
    refine palette.equivariant_of_picked (fun x => (w.picked x).over) ?_
    intro A hA m x z j _ _ t
    obtain ⟨rfl,-⟩ := t.unique hA (w.picked x)
    exact w.picked _
  refine h.cart_over.image ?_
  have st : (hanging L).gd.Stable (ptMap (target L) ⁻¹' s) := by
    intro a
    simp only [mem_preimage, ← ptMap_comp]
    rfl
  intro a
  simp only [mem_preimage, ptMap_comp]
  exact st.preimage W.equivariant.map a

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [MarkerOrientation R.p R.k R.n R.E]
  [BMLaws (Space R.k)] [CycleAPI R.k] [Good (pt R.k)] [ChowPointAPI R.k]

variable (sm : Smaller L)

include sm

omit [CycleAPI R.k] [ChowPointAPI R.k] in
private lemma packet_good : Good (Packet S i L.a) :=
  (sm.proper (BProper.id _)).proper.rep.source

private lemma mirror : Slide.Mirror (target L) (mark L) := by
  have := packet_good L sm
  refine ⟨fun s => (readN L (incl s)).comp (ofCH _),fun s cs => ?_,?_⟩
  · have := locus.good cs
    exact (sm.proper (proper cs)).bijective.comp
      (Function.bijective_iff_has_inverse.mpr ⟨fun a => a.eval (ptClass _),ofCH_eval,ofCH_eval_pt⟩)
  · intro s t cs ct h x
    have := locus.good cs
    have := locus.good ct
    have n := sm.proper (proper ct)
    have e : ofCH _ (push (sub h) x) = (ofCH _ x).post (sub h) rfl := by
      refine Eq.trans ?_ (ofCH_eval_pt _)
      erw [Op.post_eval _ (proper_sub cs h) n.proper.rep, ofCH_eval]
    rw [LinearMap.comp_apply,e]
    exact n.larger (proper_sub cs h) _

variable [ChowCharge R.k] [ChargeAPI R.k] [WK.StackAPI R.k] [WrapAPI R.k]
  [CarrierAPI R.k] [FlatBasic R.k] [BranchExcisionAPI R.k]
  [MarkerAPI R.p R.k R.n R.E]

lemma lantern (pm : BProper (mark L))
    (br : BrightSupport R.p (palette.action W.act Unit).gd (palette.cap W.proj Unit)) :
    Function.Surjective (EO.charge : _ →ₗ[ℚ] Micro L W) := by
  have := packet_good L sm
  obtain ⟨w⟩ := WrapAPI.wrap (sm.masked W).branch
  let A := ptMap (spineRep L) ⁻¹' range (ptMap W.i)
  have b : Slide.Piece A (target L) (mark L) W.i w.mark (palette.proj _ _) :=
    ⟨W.closed, (swing L W.equivariant.cart_over.range).symm, w.classifier.toIsEnvelope, pm⟩
  exact Slide.beam b (W.closed.pt.isClosed_range.preimage (continuous_ptMap _))
    (fun x => ⟨_,target_rep L x⟩) (mirror L sm) (frame_stable L W w)
    w.hits br (sm.masked W).bijective.injective

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
