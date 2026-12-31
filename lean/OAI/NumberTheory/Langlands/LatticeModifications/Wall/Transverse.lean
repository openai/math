module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Fan
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-! Transversality with respect to wing gauge motions. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Langlands.AG Space Shape

lemma split_pt {k : Type} [Field k] {X Y : Space k} (x : pt k ⟶ X)
    (z : (prod X Y).Pt) (h : ptMap prod.fst z = bpt x) :
    ptMap (prod.lift (toPt Y ≫ x) (𝟙 Y)) (ptMap prod.snd z) = z := by
  let i := prod.lift (toPt Y ≫ x) (𝟙 Y)
  have s : IsPullback i (toPt Y) prod.fst x :=
    IsPullback.of_right (.id_horiz _) rfl (prod.isPullback X Y).flip
  obtain ⟨w,rfl,_⟩ := s.exists_pt z _ h
  have : ptMap prod.snd (ptMap i w) = w := by rw [← ptMap_comp]; exact ptMap_id _
  rw [this]

variable {R : Roster} {S : Shape R} {X Y Z : Space R.k}

/-- A pointed slice in raw coordinates. Transversality asks for
the motion fan to be isolated above its target. -/
def Transverse {l : ℕ} [NeZero l] (f : Z ⟶ S.atlas l) (z : pt R.k ⟶ Z) : Prop :=
  IsolatedAt ((S.atlasAct l).fan l f) (prod.lift z (S.loftOrigin l))

namespace Shape

variable {l : ℕ} [NeZero l] (x : S.FullMat (baseAlg R.k))

def dais (l : ℕ) : pt R.k ⟶ S.atlas l :=
  (ptIso _).hom ≫ ofPoint (jet l x)

lemma origin_flight :
    S.loftOrigin l ≫ flight l l x l = dais x l := by
  rw [loftOrigin,Category.assoc,dais]
  congr 1
  refine hom_ext fun _ _ => ?_
  change (flight l l x l).app ((S.loft l).map _ _) = _
  erw [Hom.naturality,flight_zero]
  rfl

lemma fan_incides (f : Z ⟶ S.atlas l) (v : (prod Z (S.loft l)).Pt)
    (e : ptMap ((S.atlasAct l).fan l f) v = bpt (dais x l)) :
    ptMap f (ptMap prod.fst v) = ptMap (flight l l x l) (ptMap prod.snd v) := by
  have s := pb.isPullback ((S.atlasAct l).fan l f) (dais x l)
  obtain ⟨w,rfl,_⟩ := s.exists_pt v _ e
  simp only [← ptMap_comp]
  congr 1
  refine hom_ext fun A t => ?_
  rw [comp_app,comp_app,comp_app,comp_app,flight_act]
  have ht := ((S.atlasAct l).fan_eq ..).mp t.2
  have E : (dais x l).app t.1.2 = jet l (launch x A) := map_jet ..
  rw [E] at ht
  exact ht


variable {f : Z ⟶ S.atlas l} {z : pt R.k ⟶ Z}

/-- Transversality if among points near z mapping into the raw orbit
the wing coordinates of f (centered at f(z)) are fixed. -/
lemma transverse_of_wing [WingIsolation R]
    (hf : z ≫ f = dais x l) (hi : IsolatedAt f z)
    {s : Set Z.Pt} (hs : IsOpen s) (hz : bpt z ∈ s)
    (hw : ∀ v ∈ s, ∀ a : (S.gd l).arr.Pt, ptMap (S.gd l).src a = ptMap f v →
      ptMap (S.gd l).tgt a = ptMap f (bpt z) →
      ptMap (wing (jet l x)) (ptMap f v) = ptMap (wing (jet l x)) (ptMap f (bpt z))) :
    Transverse f z := by
  obtain ⟨t,ht,zt,hf'⟩ := hi
  obtain ⟨u,hu,zu,hu'⟩ := WingIsolation.span l l x
  refine ⟨_, ((hs.inter ht).preimage (continuous_ptMap prod.fst)).inter
    (hu.preimage (continuous_ptMap prod.snd)), ⟨?_,?_⟩,?_⟩
  · rw [Set.mem_preimage, ← bpt_comp]
    exact ⟨hz,zt⟩
  · rw [Set.mem_preimage, ← bpt_comp]
    exact zu
  rintro v ⟨⟨vs,vt⟩,vu⟩ e
  let P := S.atlasAct l
  have eve : ptMap (P.fan l f) v = ptMap f (bpt z) :=
    e.trans (by rw [← bpt_comp, ← bpt_comp]; exact congrArg bpt (P.fan_origin f z))
  have he := hw _ vs (ptMap (P.nozzle l f) v) (by rw [← ptMap_comp, ← ptMap_comp]; rfl)
    (by rw [← ptMap_comp]; exact eve)
  rw [← bpt_comp,hf] at eve
  have fw : ptMap f (bpt z) = ptMap (flight l l x l) (bpt (S.loftOrigin l)) := by
    rw [← bpt_comp, ← bpt_comp, origin_flight,hf]
  have ev := fan_incides x f v eve
  rw [ev,fw] at he
  have ey := hu' _ vu (by simpa only [spanWing,ptMap_comp])
  rw [ey, ← fw] at ev
  rw [← split_pt z v (hf' _ vt ev), ey, ← bpt_comp]
  rfl


omit [NeZero l] in
lemma kpointFoot (x : S.FullMat (baseAlg R.k)) (u : pt R.k ⟶ S.atlas l)
    (h : u.app (A := baseAlg R.k) () = jet l x) : u = dais x l := by
  refine hom_ext fun A _ => ?_
  have := u.naturality (fromBase A) ()
  rw [h] at this
  exact this

lemma exists_dais (u : pt R.k ⟶ S.atlas l) : ∃ x, u = dais x l :=
  ⟨Increment.roll (Increment.good_decode (u.app (A := baseAlg R.k) ())),
    kpointFoot _ _ (Increment.turn_decode _).symm⟩

lemma transverse_of_orbit [WingIsolation R]
    {s : Set Z.Pt} (hs : IsOpen s) (hz : bpt z ∈ s)
    (hu : ∀ v ∈ s, ∀ a : (S.gd l).arr.Pt, ptMap (S.gd l).src a = ptMap f v →
      ptMap (S.gd l).tgt a = ptMap f (bpt z) → v = bpt z) :
    Transverse f z := by
  obtain ⟨x,hx⟩ := exists_dais (z ≫ f)
  refine transverse_of_wing x hx ⟨s,hs,hz,fun v hv e => ?_⟩ hs hz
    (fun v hv a p q => by rw [hu v hv a p q])
  refine hu v hv (ptMap (S.gd l).id (ptMap f v)) ?_ ?_
  · cases ptMap f v; simp
  · rw [e]; cases ptMap f (bpt z); simp

end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
