module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clearance

/-! # Free varying wing fibers -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l] (x : S.atlas l (baseAlg R.k))

def sailMap :
    (S.atlas l ×ₛ S.loft l) ⟶ R.meadow (S.Wing l) ×ₛ S.atlas l :=
  prod.lift (prod.fst ≫ wing x) ((S.atlasAct l).fan l (𝟙 _))

lemma sail_iso [WingIsolation R] :
    IsolatedAt (sailMap x) (prod.lift ((ptIso _).hom ≫ ofPoint x) (S.loftOrigin l)) := by
  obtain ⟨m,rfl⟩ : ∃ m, x = jet l m := ⟨_,(Increment.turn_decode x).symm⟩
  let xo := dais m l
  let yo := S.loftOrigin l
  let z := prod.lift xo yo
  let f := (S.atlasAct l).fan l (𝟙 _)
  have fan : z ≫ f = xo := (S.atlasAct l).fan_origin (𝟙 _) xo
  obtain ⟨s,o,i,h⟩ := WingIsolation.span l l m
  refine ⟨_,o.preimage (continuous_ptMap prod.snd),?_,?_⟩
  · rw [Set.mem_preimage, ← bpt_comp]
    exact i
  intro v hv e
  have q : ptMap f v = bpt xo := by
    have a := congrArg (ptMap prod.snd) e
    rw [←ptMap_comp,←ptMap_comp] at a
    exact a.trans (by change ptMap f (bpt z) = _; rw [← bpt_comp, fan])
  have a := fan_incides m (𝟙 _) v q
  rw [ptMap_id] at a
  have vy : ptMap prod.snd v = bpt yo := h _ hv (by
    have d := congrArg (ptMap prod.fst) e
    rw [←ptMap_comp,←ptMap_comp] at d
    change ptMap (prod.fst ≫ wing _) v = ptMap (prod.fst ≫ wing _) (bpt z) at d
    rw [spanWing,ptMap_comp,← a,←ptMap_comp,d,ptMap_comp,ptMap_comp,← bpt_comp z,
      ← bpt_comp (S.loftOrigin l),origin_flight]
    rfl)
  rw [vy, ← bpt_comp, origin_flight] at a
  rw [← split_pt _ v a,vy,← bpt_comp]
  rfl

/-- Even nonzero wing fibers, if projecting to a ground point, are locally
discrete on the thin stable locus. -/
def LeanSlice (x : S.atlas l (baseAlg R.k)) (y : (S.atlas l).Pt) : Prop :=
  ∀ v, v ⤳ y → ∀ z : pt R.k ⟶ R.meadow (S.Wing l),
    ptMap (wing x) v = bpt z →
    ∀ c, (S.gd l).Stable c → v ∈ c →
      (∀ w ∈ c, dimCl w ≤ Fintype.card (S.Wing l)) →
      dimCl v = 0

variable [WingIsolation R] [Clearance R.toGround] [MeadowQP R.toGround]
  [ChartDimAPI R.k]

lemma leanSlice_local :
    ∃ s, IsOpen s ∧ point x ⊥ ∈ s ∧ ∀ y ∈ s, LeanSlice x y := by
  let i := prod.lift (𝟙 (S.atlas l)) (toPt _ ≫ S.loftOrigin l)
  have ha := (flightPQP (S := S) (l := l)).charted
  have w := MeadowQP.pqp (G := R.toGround) (S.Wing l)
  have hl := (w.openImm loft_open.2).charted
  obtain ⟨s,o,h,q⟩ := Clearance.qf (ha.prod hl) (w.charted.prod ha) (sail_iso x)
  refine ⟨_,o.preimage (continuous_ptMap i),?_,?_⟩
  · have : point x ⊥ = bpt ((ptIso _).hom ≫ ofPoint x) := by
      rw [bpt_comp,ptMap_ofPoint]
      exact congrArg _ (Subsingleton.elim ..)
    rw [this, Set.mem_preimage, ← bpt_comp]
    exact h
  intro y ys v gen z e c st vc dim
  obtain ⟨g,m,ll,d⟩ := Clearance.free ha loft_open.2 (ptMap i v)
  have : ptMap prod.fst (ptMap i v) = v := (ptMap_comp ..).symm.trans (ptMap_id _)
  rw [this] at ll d
  have gs := (m.trans (gen.map (continuous_ptMap i))).mem_open o ys
  have b := d.trans (q (w.charted.prod ha) (.id_horiz _) g (by rwa [ptMap_id]))
  have eq := split_pt z (ptMap (sailMap x) g) (by
    rw [←ptMap_comp]
    change ptMap (prod.fst ≫ wing x) g = _
    rw [ptMap_comp,ll,e])

  rw [←eq] at b
  have b' := b.trans (ha.dimCl_map_le (w.charted.prod ha) _ _)
  have a := st (ptMap ((S.atlasAct l).nozzle l (𝟙 _)) g)
  rw [←ptMap_comp, ←ptMap_comp] at a
  rw [←ptMap_comp] at b'
  have l' := b'.trans (dim _ (a.mp (show ptMap prod.fst g ∈ c by rwa [ll])))
  apply nonpos_iff_eq_zero.mp
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp (l'.trans_eq (zero_add _).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
