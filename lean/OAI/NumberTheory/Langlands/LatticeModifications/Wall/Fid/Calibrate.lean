module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Diviner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PlumbWing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {R : Roster}
  {S : Shape R} {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l}

private lemma badge [WeightAtlasAPI R] [ChartDimAPI R.k] [S.BedAPI] [S.OrbitLaw]
    (h : S.Stand f) (x) : ∃ b : Badge S (baseAlg R.k), b.low l = f.app x := by
  have t := h.closure_thin
  obtain ⟨y,e⟩ := t.charted.exists_ratPt_lift (S.bed _).charted (y := f.app x)
    (f := ((S.atlas l).red _).ι)
    (by rw [range_red]; exact subset_closure ⟨_,ptMap_ratPt f x⟩)
  obtain ⟨i,hi⟩ := WeightAtlasAPI.inspect (f.app x)
  obtain ⟨b,hb⟩ := Shape.OrbitLaw.through t.charted t.dim t.closed t.stable y _ (hi.trans e.symm)
  exact ⟨b, by rw [Badge.low,hb,hi]⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]

@[expose] public def ChamberRule (S : Shape R) : Prop :=
  ∀ {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l},
    S.Stand f → IrreducibleSpace X.Pt →
    ∀ P : Reframe.Raw S l X, P.Equivariant (S.atlasAct l) f →
    ∀ {U : Space R.k} [Good U] (u : U ⟶ X), PQPChart u → ∀ y,
      (∃ b : Badge S (baseAlg R.k), b.low l = f.app (u.app y)) →
      Nonempty (Chamber P u y) ∧
      (∀ (t : Chamber P u y) z q, t.Reads z q ↔ q = S.wingNumber f z (u.app y))

variable [ChowModelAPI R.k] [FlatBasic R.k] [CycleAPI R.k]
  [Ground.Basis R.toGround] [LocalDegreeAPI R.k] [ChowPointAPI R.k]
  [ECyAPI R.k] [AffPosAPI R.k]
  [ChartDimAPI R.k] [WeightAtlasAPI R]
  [S.WhirAPI] [S.BedAPI] [S.OrbitLaw]

public lemma diviner_of [S.CrossingLaw] (rule : ChamberRule S) : Diviner S := by
  intro l _ X f hx hd hi Q hq
  have h : S.Stand f := ⟨hx,hd,_,_,hq.actor_cart⟩
  refine ⟨?_,⟨Q,hq⟩, badge h, h.whir.fin, ?_, fun b => b.freely, ?_, h.wing_one hi, ?_, ?_⟩
  · obtain ⟨x,_⟩ := hx.exists_ratPt isClosed_univ.isLocallyClosed Set.univ_nonempty
    exact ⟨x⟩
  · intro b x e P hp A v
    rw [hp.recover,f.naturality, ← e, Badge.low_act,Badge.low_map]
    exact (S.atlasAct _).act_congr (Reframe.lower_wingActor ..).symm rfl
  · intro P hp x x' b b' e e'
    obtain ⟨a,w,g,s⟩ := Shape.CrossingLaw.transitive hx hd hi hp x x' b.data b'.data e e'
    obtain ⟨j,v⟩ := Badge.starry (show (b.act a w).data = b'.data from g)
    exact ⟨a,w,j,v,s⟩
  · intro x
    obtain ⟨U,u,hu,s⟩ := hx.atlas
    exact ⟨_,u,hu,hu.charted.exists_ratPt_lift hx (s _)⟩
  · intro P hp U u hu y
    have := hu.good
    obtain ⟨t,ht⟩ := rule h hi P hp u hu y (badge h _)
    exact ⟨hu.good,t,ht,fun z => (S.whirLaw l).chart h.whir hu z y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
