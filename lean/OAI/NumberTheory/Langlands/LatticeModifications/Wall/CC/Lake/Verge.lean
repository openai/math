module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake.Lawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Wick
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic

/-!
# Extending coordinates to the verge
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space Ordnance

variable {D : Ordnance S} {f : Fan S} (X : D.PeakBody f) {A B : R.Alg}

namespace Lake

namespace Green
variable {X} (g : Green X)

private abbrev w := X.farm.space.onSet g.verge
private abbrev t := X.farm.param.over g.w.ι
private lemma open_w : OpenImm g.w.ι := openImm_onSet g.verge_open
private lemma zeros : g.t.sec.zeroSet = ptMap g.w.ι ⁻¹' X.farm.param.sec.zeroSet :=
  X.farm.param.sec.zeroSet_pull _

private lemma root {p} (h : g.t.RootPoint p) : X.farm.param.RootPoint (ptMap g.w.ι p) := by
  unfold Parameter.RootPoint at h
  rw [g.zeros] at h
  refine ⟨h.1, fun q hq le => ?_⟩
  obtain ⟨q,rfl⟩ := (Pt.le_iff.mp le).mem_open g.open_w.isOpen ⟨p,rfl⟩
  have iff (x y) : ptMap g.w.ι x ≤ ptMap g.w.ι y ↔ x ≤ y :=
    g.open_w.pt.isInducing.specializes_iff
  exact (iff _ _).mpr (h.2 hq ((iff ..).mp le))

private lemma in_neat (x : g.w.space A) (h : IsUnit (g.t.val x)) (p) :
    point x.val p ∈ g.neat :=
  g.air_verge ⟨(airspace_pt _).mpr h p,x.property p⟩

private def growing (x : g.w.space A) (h : IsUnit (g.t.val x)) :
    (grass X).space A :=
  ⟨x.val,fun q => g.lawn_neat (g.in_neat x h q)⟩

private def stem (r : S.Rung) : Wick.Oil g.t where
  r x h := CC.proj _ ((g.plus r).app (g.growing x h))
  map φ x h _ := by
    rw [← proj_map, ← (g.plus r).naturality]; rfl
  unit x h := (g.plus_unit _ (g.in_neat x h) _).map _

variable [ChartedAPI R.k]
private lemma cw : Charted g.w.space :=
  X.sound.charted.openImm g.open_w

variable [RowsAPI R.k]

private lemma extended (r : S.Rung) :
    ∃ s : (QC.unit g.w.space).Sec, ∀ {A} (x : g.w.space A) hx,
      s.eval x = (g.stem r).r x hx := by
  refine Wick.extend _ g.cw (X.sound.normal.openImm g.open_w) ?_ ?_
  · rw [g.zeros, ← Set.preimage_compl, ← airspace_eq]
    exact (airspace_dense X).preimage g.open_w.isOpenMap
  intro p hp
  obtain ⟨a,y,eq,e,-⟩ := g.calm.dip (g.root hp)
  have hm q : point a.x q ∈ g.verge := by
    have le : point a.x q ⤳ a.center :=
      (IsLocalRing.specializes_closedPoint _).map (continuous_point _)
    rw [eq] at le
    refine le.mem_open g.verge_open ?_
    cases p with | point _ v j => exact v.property j
  let b : g.t.Touch := ⟨a.A,⟨a.x,hm⟩,a.hx,a.norm⟩
  refine ⟨b,g.open_w.injective eq,1 + CC.proj _ ((vec X).app y r),?_⟩
  let x := g.growing _ (Parameter.unit b.A rfl b.hx)
  change a.A.ι.hom _ = CC.proj _ (1 + (vec X).app (g.pick.app x) r)
  have z : (proj X).app ((Y X).map a.A.ι y) = x.val := by rw [(proj X).naturality,e]; rfl
  erw [map_add,map_one,map_add,map_one,g.picked _ _ z,(vec X).naturality]
  exact congrArg _ (proj_map a.A.ι ((vec X).app y r)).symm

/-- Extension law on all of verge, pulling back core coordinates. -/
private lemma pedals :
    ∃ k : g.w.space ⟶ R.meadow S.Rung, ∀ {A} (y : Y X A) (x : g.w.space A),
    (proj X).app y = x.val → IsUnit (X.farm.param.val x.val) →
    (R.meadowFlat _).app ((vec X).app y) = (R.meadowFlat _).app (k.app x) := by
  choose s hs using g.extended
  let j : g.w.space ⟶ R.unitFlat S.Rung :=
    ⟨fun x => ((), fun r => (show _ from (s r).eval x) - 1), by
      intro A B φ x
      refine Prod.ext rfl (funext fun r => ?_)
      have h : φ ((s r).eval x) = (s r).eval (g.w.space.map φ x) := (s r).naturality φ rfl
      exact ((φ.hom.map_sub ..).trans (congrArg₂ _ h φ.hom.map_one)).symm⟩
  have := g.cw.isPerfect R.p
  let k := perfection.homLift R.p j ≫ inv (R.meadowPerf _)
  have eq : k ≫ R.meadowFlat _ = j := by
    unfold k; rw [Ground.meadowFlat,Category.assoc, IsIso.inv_hom_id_assoc, perfection.homLift_proj]
  refine ⟨k,fun y x e u => ?_⟩
  rw [← comp_app k,eq,R.meadowFlat_app]
  refine Prod.ext rfl (funext fun r => ?_)
  change CC.proj _ ((vec X).app y r) = (s r).eval x - 1
  rw [hs r x u]
  change _ = CC.proj _ (1 + (vec X).app (g.pick.app (g.growing x u)) r) - 1
  rw [g.picked y _ e,map_add,map_one,add_sub_cancel_left]


lemma whole (sep : Separated (proj X)) :
    IsoAbove (proj X) (lawn X ∪ g.verge) := by
  have := g.calm.charted.fpqcSheaf
  have := X.sound.charted.fpqcSheaf
  refine isoUnion g.lawnOpen g.verge_open g.iso ?_
  obtain ⟨k,hk⟩ := g.pedals
  let j : g.w.space ⟶ air X := prod.lift g.w.ι k
  have dense : Dense (ptMap j ⁻¹' Set.range (ptMap (incl X))) := by
    refine ((airspace_dense X).preimage g.open_w.isOpenMap).mono ?_
    refine byPerfect fun {A} _ x p uniq m => ?_
    have u := (airspace_pt x.val).mp fun q => (uniq q).symm ▸ m
    obtain ⟨y,e,-⟩ := g.iso _ (g.growing x u).property
    have eq := hk y x e u
    rw [R.meadowFlat_app,R.meadowFlat_app] at eq
    have v : (vec X).app y = k.app x :=
      funext fun r => proj_inj (congrFun (congrArg Prod.snd eq) r)
    have ey : (incl X).app y = j.app x := Prod.ext e v
    exact ⟨point y p, congrArg (point · p) ey⟩
  obtain ⟨l,e⟩ := g.calm.closed.exists_lift_of_dense g.cw.reduced _ dense
  have eq : l ≫ proj X = g.w.ι := by rw [proj,← Category.assoc,e]; rfl
  refine isoAbove_of_section g.verge_open g.calm.charted sep eq (fun z mz =>
    closure_mono ?_ ((g.verge_open.preimage (continuous_ptMap _)).inter_closure
      ⟨mz,g.calm.dense z⟩))
  refine byPerfect fun {A} _ y p uniq m => ?_
  let x : g.w.space A := ⟨(proj X).app y, fun q => (uniq q).symm ▸ m.1⟩
  have ex : (proj X).app y = (proj X).app (l.app x) :=
    congrArg (fun f : _ ⟶ _ => Hom.app f x) eq.symm
  have eu := (g.iso.unique_app (fun q => (uniq q).symm ▸ g.maps m.2) ex).symm
  exact ⟨point x p, congrArg (point · p) eu⟩

end Green

structure Opening (u : Set X.farm.space.Pt) : Prop where
  allows : IsOpen u
  roots {p} : X.farm.param.RootPoint p → p ∈ u
  blue : Set.MapsTo (ptMap (proj X)) (blue X) u
  iso : IsoAbove (proj X) u

variable {X}

lemma opening [VistaAPI S] [ChartDimAPI R.k] [RowsAPI R.k]
    (w : Calm X) (h : OpenImm f.meadow) {n}
    (d : DimLE X.farm.space (n+1))
    (top : ∀ p, X.farm.param.RootPoint p → HasDim p n) :
    ∃ u, Opening X u := by
  have g := w.green h
  refine ⟨_,g.lawnOpen.union g.verge_open,fun p => Or.inr (g.verge_root d p (top _ p)),
    fun _ m => Or.inl (g.maps m), g.whole ?_⟩
  have k := VistaAPI.vista f
  have m : Separated (R.meadow S.Rung).toPt := h.separated.comp k.proper.separated
  exact (PQPProper.of_closedImm w.charted
    (X.sound.charted.prod (k.charted.openImm h)) w.closed).separated.comp
      (m.base (prod.isPullback ..).flip)

end Lake
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
