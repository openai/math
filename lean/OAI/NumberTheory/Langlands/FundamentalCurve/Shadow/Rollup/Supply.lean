module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.PackLevel
public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Diffuse
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Screen.Display.DisplayPencils
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.TransverseWire

/-!
# Supply at levels

Close packing and diffuse pencil API conditional on transverse
projection, arithmetic returns, core scores, consoles and pencils.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup
open scoped Ac
open ArithmeticIntersections Transverse

private theorem diffuse_map {C D : Ac} [Tensor C] [Tensor D] (F : TFun C D)
    {X : C} {f : Mor X X} (h : f.Diffuse) : (F.map f).Diffuse := by
  apply Mor.IsIso.of_seq_left _ (F.mul X X).hom_isIso
  rw [Mor.sub_seq,F.mul_nat_right,F.mul_nat_left,← Mor.seq_sub,← AF.map_sub]
  exact (F.mul _ _).hom_isIso.seq (F.map_isIso h)

/-- Compare after stabilization by padding to equal lengths. -/
private theorem compare {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    (s : Strong (len A)) {X Y} (h : len A X ≤ len A Y) :
    ∃ (W : A) (i : Mor (X ⊗ₒ W) (Y ⊗ₒ W)) (p : Mor (Y ⊗ₒ W) (X ⊗ₒ W)),
      len A W = 1 ∧ i ≫ₐ p = aid _ := by
  have c : (TFun.id A).Compresses (len A) := s.universal.compresses (fun _ => rfl)
  obtain ⟨Z,e⟩ := s.all_sizes _ (sub_nonneg.mpr h)
  have eq : len A (bip X Z) = len A Y := by
    rw [Length.bip,e,add_sub_cancel]
  obtain ⟨W,w,_,iso⟩ := c.ambient (X := bip X Z) Y (Mor.IsIso.aid _).monic eq
  let l : IsoA (bip X Z ⊗ₒ W) (Y ⊗ₒ W) := iso.iso
  refine ⟨W,bip.inl ▷ₐ W ≫ₐ l.hom, l.inv ≫ₐ bip.fst ▷ₐ W,w,?_⟩
  rw [Mor.seq_assoc,IsoA.hom_inv_seq,← wr_seq,bip.inl_fst,tMap_aid]

variable {B : Base} [B.R.NeutralTensor] [HaveConsole]

private theorem display :
    B.console.screen.Display B.R.ngT := by
  refine B.screen_stable.display _ (fun u => ?_) (fun u f h => ⟨h.iso.inv,h.iso.hom_inv,h.iso.inv_hom⟩)
  let L : B.Live → B.R.N := Subtype.val
  have pos x : 0 < len B.R.N (L x) :=
    x.property.trans_eq (B.R.rkNG_aid _)
  exact Bin.len_pos pos u

variable {T : Tower B} [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]

omit [HaveConsole] in
private theorem inter (s : Strong (len B.R.N)) : L.wires.Interchange where
  exists_size h :=
    let ⟨X,e⟩ := s.all_sizes _ h
    ⟨_, (size_n L X).trans e⟩
  compare_size {X Y} h := by
    have sub : len B.R.N X ≤ len B.R.N Y := by erw [← size_n L,← size_n L]; exact h
    obtain ⟨S,i,p,w,e⟩ := compare s sub
    refine ⟨B.R.nWeak S,_,_,by rw [size_n,w]; exact one_pos,
      L.clear_nWeak i,L.clear_nWeak p,?_⟩
    exact (B.R.nWeak.map_seq ..).symm.trans (by rw [e,AF.map_aid]; rfl)

private theorem supply (s : Strong (len B.R.N)) (hr : Reservoir B.R) : L.Supply := by
  let : AllLengths B.R.N := ⟨s.all_sizes⟩
  obtain ⟨X,hX,f,hf⟩ := hr.diffuse
  have size := (size_n L X).trans hX
  have diff := diffuse_map B.R.nWeakT hf
  have clear := L.clear_nWeak f
  have stable : L.frame.screen.Stable := B.screen_stable
  have sound := L.frame_good.toSound
  refine ⟨stable,inter L s,fun X => hr.pack L X, ⟨_,size,_,diff,clear⟩, ?_,
    merges_generic sound stable (hr.supply L), merges_reader sound stable (hr.supply L)⟩
  let x : B.Live := ⟨B.R.nWeak X,one_pos.trans_eq size.symm⟩
  obtain ⟨j,jx,-⟩ := B.pool.fresh_finset ∅ x
  let u := B.pool.single x j jx
  refine ⟨j,L.frame.put u (B.R.nWeak.map f),?_,(L.frame_good.pres u).clear_iff.mpr clear⟩
  rw [← (show u.rows = {j} from Pool.Word.rows_single ..)]
  exact (display.diffuse_iff u (B.R.nWeak.map f)).mpr (diffuse_map B.R.ngT diff)

public theorem haveSupply [HaveLevelScores] [BaseStrongAPI] [HaveDiffuse]
    (hr : ∀ (B : Base) [B.Valid] [B.R.NeutralTensor], Reservoir B.R) :
    HaveSupply where
  pencils _ := display.pencils
  diffuse B := by
    intro _ _
    let : AllLengths B.R.N := ⟨(BaseStrongAPI.strong B).all_sizes⟩
    exact Reservoir.diffuse (hr B)
  supply L := supply L (BaseStrongAPI.strong _) (hr _)

