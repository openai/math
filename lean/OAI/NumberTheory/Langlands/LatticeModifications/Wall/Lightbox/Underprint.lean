module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Smaller
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
public import OAI.NumberTheory.Langlands.AG.GD.Acyclic.Acyclic
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.Excision
import OAI.NumberTheory.Langlands.AG.GD.CartAcyclic
import OAI.NumberTheory.Langlands.AG.ColoringZariski

/-!
# Smaller-supported insertion via masks
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

open Subpacket Mint

/-!
Calibration through a masked branch. Close variant of
`Subbranch.inserts`, keeping the masked palette as object sampled.
-/

section
open palette Subpacket.Subbranch

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]
  [EOCalibrationAPI k] [EOShellAPI k] [AmpleAPI]
  [ChargeAPI k] [WK.StackAPI k] [GD.ThinsAPI k] [GD.TempleAPI k]
  [WrapAPI k] [Orientation k] [BMLaws (Space k)] [CycleAPI k] [ChowModelAPI k] [FlatBasic k]
  {U V : Space k} {G : GD U} {f : V ⟶ U} {F : G.Action f}
  {A : Type} [Preorder A]

private lemma mask_insert (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (hf : BRep f)
    (w : Wrap f) (W : Subbranch F)
    (T : Node.Tower k A) (a : A) {i : (T.obj a).space ⟶ palette f Unit}
    (u : GD.Map (T.obj a).gd (action F Unit).gd i)
    (e : ptMap i ⁻¹' cap f Unit = (T.obj a).cap)
    (reach : ∃ b, ∃ h : a ≤ b, Reach p ((T.step h).map.trans u))
    (x : Op W.proj) (α : (T.obj a).E)
    (witness : ∀ y, EO.op y = w.focus (W.enlarge x) → EO.pull u e y = α) :
    ∀ (m : W.Mask w)
      (z : EO (action W.act Unit).gd (cap W.proj Unit)), EO.op z = m.wrap.focus x →
      Underlay T a α (u.trans m.equivariant.map) z := by
  intro m z hz
  have ep : ptMap (i ≫ m.u) ⁻¹' cap W.proj Unit = ptMap i ⁻¹' W.patch w := by
    rw [← m.patch]
    ext
    simp [ptMap_comp]
  have d := (Set.preimage_mono (W.sub w)).trans e.subset
  refine ⟨color_support m.wrap, ep.subset.trans d, ?_, ?_⟩
  · rw [EO.pullLE_via _ ep d, EO.pull_trans _ _ rfl m.patch,
        ← EO.pull_enlarge (W.patch_support w) (color_support w) (W.sub w) _ _ e d]
    exact witness _ (W.focus_image hf (m.pull_focus hf hz))
  · obtain ⟨b,h,r⟩ := reach
    exact ⟨b,h,(m.calibration p r rfl).lift z⟩

end

section
variable {R : Roster} {S : Shape R} {i : R.I}

lemma masked [ChowBM R.k] [Biv (Space R.k)] [BMLaws (Space R.k)]
    [CycleAPI R.k] [WrapAPI R.k]
    [Zariski S.auxiliary] [JetAcyclic R.p R.k R.n R.E]
    (L : SlotLevel (S.profile i).word) (s : Shows L)
    (W : Subbranch (hanging L)) : Masked L W := by
  have e : 0 < (L.s : ℕ∞) := (L.range.pos.trans_le L.range.le).trans_le L.room.le
  have j := JetAcyclic.acyclic (p := R.p) (k := R.k) (n := R.n) (E := R.E)
    (show 0 < L.s by exact_mod_cast e)
  have b := W.branch s.branch
  have : Zariski (Room L) := by unfold Room; infer_instance
  have := palette.zariski (WrapAPI.colorable b) Unit
  have ac : (palette.action W.act Unit).gd.Acyclic :=
    ((j.action _).action _).action _
  have c := palette.closed_cap b Unit
  exact ⟨b, W.exists_mask,
    fun x _ => ac.degree_op (palette.stable_cap _ _) c x,
    ac.bijective_op (palette.stable_cap _ _) c⟩

end

variable {R : Roster} {S : Shape R} {a l : ℕ} (i : R.I)
  [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [TrayAPI R.p R.k R.n R.E]
  [WrapAPI R.k] [CourtyardAPI R.k] [ChartedAPI R.k] [AmpleAPI]
  [GD.TileAPI R.k] [ScanAPI R] [Oven R] [Gr.StageAPI R.k]
  [LandAPI S] [Subsingleton R.I]
  [BranchGeometryAPI R.k] [Orientation R.k] [EtaleModelAPI R.k]
  [FlatBasic R.k] [QPFlatAPI R.k] [SmoothModelAPI R.k]

private lemma reach (b : S.Bright l) (x : Years S a l) :
    ∃ y, ∃ e : x ≤ y, Subbranch.Reach R.p
      (((S.reel i a l Unit).step e).map.trans (displayMap x.2.1 i)) := by
  obtain ⟨y,e,tem⟩ := (Oven.baked b i Unit x).exists
  have low := x.2.1.ice (b.mono x.2.2) i Unit
  have high := y.2.1.ice (b.mono y.2.2) i Unit
  obtain ⟨_,s⟩ := high.smooth
  let v := x.2.1.step y.2.1 e i Unit
  refine ⟨y,e, ⟨high.bead.smooth high.obj s,
    (high.floor.airy.arr high.floor.chart).1, high.floor⟩, _,_,
    ⟨low.obj,low.arr,low.approx⟩, _,v.map.trans (x.2.1.beacon i Unit),
    _, skyMap x.2.1 i, ?_, ?_, ?_⟩
  · erw [Category.assoc, palette.bank_proj]; rfl
  · exact congrArg (fun f => v.map.arr ≫ f ≫ (skyMap x.2.1 i).arr)
      (Reed.repeat_arr (palette.action (x.2.1.ppAct i) Unit))
  · have he : ptMap (v.f ≫ display x.2.1 i) ⁻¹' selected _ =
        (y.2.1.node i Unit).cap := by
      ext
      rw [Set.mem_preimage, ptMap_comp, ← Set.mem_preimage, display_selected]
      exact Set.ext_iff.mp (x.2.1.step_strict y.2.1 e i Unit) _
    erw [he]
    exact tem

lemma underprint [BranchExcisionAPI R.k]
    [ChowCharge R.k] [EOCalibrationAPI R.k] [EOShellAPI R.k]
    [ChargeAPI R.k] [WK.StackAPI R.k] [GD.ThinsAPI R.k] [GD.TempleAPI R.k]
    [BMLaws (Space R.k)] [CycleAPI R.k] [ChowModelAPI R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [MarkerOrientation R.p R.k R.n R.E] [ReelLegend R]
    (b : S.Bright l) (y : Years S a l)
    (speaks' : Speaks (y.2.1.height i)) (shows' : Shows (y.2.1.height i))
    (ch : Charged y.2.1 i) :
    Underprint i y := by
  intro w W x d e
  constructor
  · intro j hx
    erw [speaks'.order d j, e]
    exact hx.post _
  exact mask_insert R.p shows'.branch.bproper.rep w W _ y _
    (display_selected ..) (reach i b y) x _ (fun z hz => ch w d z (e.symm ▸ hz))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
