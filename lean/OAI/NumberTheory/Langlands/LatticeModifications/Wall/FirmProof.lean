module

import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Firm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.AG.Pure
import OAI.NumberTheory.Langlands.AG.ChartedDimension
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.UnramDiag

/-! # Dimension of a valid deck -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {k : Type} [Field k]

private lemma ascend {U X Y : Space k} {u : U ⟶ X} {f : X ⟶ Y}
    {s : Set Y.Pt} (hf : IsoAbove f s) (os : IsOpen s) (hu : Etale u)
    (sub : ∀ z, ptMap f (ptMap u z) ∈ s) : Etale (u ≫ f) := by
  let T := Y.onSet s
  have sq := T.isPullback_preimage f
  have oi := openImm_onSet os
  have e : Etale ((T.preimage f).ι ≫ f) := by
    have : IsIso (T.preimageMap f) := IsoAbove.iff_isIso.mp hf
    rw [sq.w]
    exact ((OpenImm.of_isIso _).comp oi).etale
  let v := (T.preimage f).lift u (by
    intro A x p
    simpa using sub (point x p))
  have hv : Etale (v ≫ (T.preimage f).ι) := hu
  exact (hv.etale_cancel (oi.base sq.flip).etale).comp e

private lemma meadow_pure_for (G : Ground) (σ : Type) [Finite σ] :
    PureDim (G.meadow σ) (Nat.card σ) := by
  have h := ((PerfectEquiv.of_isIso G.p (G.meadowPerf σ)).comp (.proj _ _)).isHomeomorph
  refine PureDim.of_homeo ?_ h.homeomorph.symm
  exact (fibersPureDim_toPt_iff
    (LocallyFiniteType.locallyFiniteExpansion
      (AffSpace.smooth_π _ _).locallyFinitePresentation.locallyFiniteType)
    _).mp (AffSpace.fibersPureDim_π _ _)

private lemma generic_total [ChartDimAPI k] {X Y : Space k} (hx : Charted X) (hy : Charted Y)
    {f : X ⟶ Y} {s : Set Y.Pt} (hf : IsoAbove f s) (os : IsOpen s)
    (d : Dense (ptMap f ⁻¹' s)) {n} (p : PureDim Y n) : PureDim X n := by
  have oi := openImm_onSet (os.preimage (continuous_ptMap f))
  have r : DenseRange (ptMap (X.onSet (ptMap f ⁻¹' s)).ι) := by
    rwa [DenseRange,range_ptMap_onSet]
  have hu := hx.openImm oi
  have e := ascend hf os oi.etale fun z =>
    (range_ptMap_onSet (ptMap f ⁻¹' s)).subset (Set.mem_range_self z)
  intro x m
  obtain ⟨u,h⟩ := hu.hasDimAtlas.dense_lift r x
  have := hx.t0
  obtain rfl := h.antisymm (m h)
  rw [hu.dimCl_etale hx oi.etale, ←hu.dimCl_etale hy e]
  exact p _ ((hu.min_etale hy e _).mpr ((hu.min_etale hx oi.etale _).mp m))

private lemma caustic [ChartDimAPI k] {X Y : Space k} (hx : Charted X) {n}
    (h : PureDim X (n+1)) {L : QC.Line X} (s : L.sheaf.Sec)
    (d : Dense s.zeroSetᶜ) {i : Y ⟶ X} (hi : ClosedImm i)
    (e : Set.range (ptMap i) = s.zeroSet) :
    PureDim Y n := by
  rw [s.zeroSet_eq,compl_compl] at d
  rw [s.zeroSet_eq] at e
  intro y m
  have w := hx.cut_dim (L := L) d h (x := ptMap i y) ⟨e.subset (Set.mem_range_self _),by
    intro x xm l
    obtain ⟨x,rfl⟩ := e.symm.subset xm
    exact ptMap_mono i (m (hi.pt.isEmbedding.isInducing.specializes_iff.mp l))⟩
  rw [dimCl_of_closedEmbedding hi.pt, Nat.cast_succ] at w
  have k : (1 : ℕ∞) ≠ ⊤ := by simp
  exact le_antisymm ((ENat.add_le_add_iff_right k).mp w.le) ((ENat.add_le_add_iff_right k).mp w.ge)

namespace Deck

open Langlands

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} [Finite σ]
    [ChartDimAPI R.k] [MeadowQP R.toGround] [LandAPI S]
    [NeZero O.level] {Y : Deck O σ}

public theorem Valid.firm (hy : Y.Valid) {d} (hd : d = Nat.card S.Rung + Nat.card σ) :
    Y.Firm d := by
  have g : Y.generic = Y.timeSec.zeroSetᶜ := by
    rw [generic,Layer.generic,R.generic_eq,Set.preimage_compl,Set.preimage_compl,
      ← QC.Sec.zeroSet_pull, ← QC.Sec.zeroSet_pull]
    rfl
  have o : IsOpen R.generic := by
    rw [R.generic_eq]
    exact (QC.Sec.isClosed_zeroSet _ (QC.unit_isLine _).isBundle).isOpen_compl
  have os : IsOpen O.generic := o.preimage (continuous_ptMap O.t)
  have op : IsOpen (ptMap (prod.fst (Y := R.meadow σ)) ⁻¹' O.generic) :=
    os.preimage (continuous_ptMap prod.fst)
  have dense : Dense (ptMap Y.project ⁻¹' (ptMap prod.fst ⁻¹' O.generic)) := by
    convert hy.dense
    ext x
    exact iff_of_eq (congrArg (· ∈ O.generic) (ptMap_comp Y.project prod.fst x).symm)
  have land := hy.layer.habit
  have w := (MeadowQP.pqp (G := R.toGround) σ).charted

  have total : PureDim Y.space (O.count d + 1) := by
    refine generic_total hy.charted (hy.layer.charted.prod w) hy.iso op dense ?_
    convert hy.layer.charted.pureDim_prod w land.pure (meadow_pure_for _ _) using 1
    rw [hd,Nat.card_eq_fintype_card,Shape.card_rung,Layer.count]
    have h := O.overhead_eq
    rw [S.overhead_eq] at h
    omega
  have r : Set.range (ptMap Y.spIncl) = Y.timeSec.zeroSet := by
    rw [Y.cart.range_ptMap,land.range,Set.preimage_compl, ← generic,g,compl_compl]
  have c : ClosedImm Y.spIncl := land.closed.base Y.cart.flip
  refine ⟨hy,hd,hy.charted.pullback land.chart_sp hy.layer.charted Y.cart,c,r,g,total,
    caustic hy.charted total (L := ⟨_,QC.unit_isLine _⟩) _ (g ▸ hy.dense) c r,?_⟩
  intro U u hu range
  have z := ascend hy.iso op hu (fun x => by
    rw [Set.mem_preimage,←ptMap_comp]
    exact range (Set.mem_range_self x))
  let sq : IsPullback prod.fst (prod.map O.forget (𝟙 (R.meadow σ))) O.forget prod.fst :=
    .of_bot (prod.isPullback _ _) rfl (prod.isPullback _ _)
  change Etale ((u ≫ Y.project) ≫ prod.map O.forget (𝟙 _))
  refine ascend (hy.layer.iso.base sq) ((o.preimage (continuous_ptMap _)).preimage
    (continuous_ptMap _)) z (fun x => ?_)
  have k : ptMap O.t (ptMap Y.map (ptMap u x)) ∈ R.generic := range (Set.mem_range_self x)
  rw [←ptMap_comp,←ptMap_comp] at k
  rw [Set.mem_preimage,Set.mem_preimage,←ptMap_comp,←ptMap_comp,←ptMap_comp]
  exact k

end Deck
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
