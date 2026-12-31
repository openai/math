module

public import OAI.NumberTheory.Langlands.LatticeModifications.PanelPair
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Stile.Ticket
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Passport.Pillar
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.UpperColumn

/-! # Traffic passport for both panel bundles -/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Stile

open AG Space GhostSystem.Lat uAtlas chain.panel

variable {R : Roster} {S : Shape R}
    (i : R.I) (j : (S.profile i).Leg)

abbrev step := (S.profile i).word.get j
abbrev side : S.ret 1 i ⟶ chain R.p R.k [step i j] :=
  returnLeg.path .. ≫ chain.edge _ _ _ j
abbrev sideOn := S.slot 1 i ≫ side i j
abbrev cap := high R.p R.k (step i j)
abbrev sole := low R.p R.k (step i j)
abbrev drop := down R.p R.k (step i j)

lemma cap_seat : VertexSeat (side i j) (foot i j) (cap i j) :=
  ⟨j,0,by intros; rw [shrinkBy_zero]; rfl⟩

lemma sole_seat : VertexSeat (side i j) (foot i j) (sole i j) :=
  ⟨j.val+1,(step i j).grShift,fun _ => rfl⟩

lemma sub_seat : VertexSeat (side i j) (foot i j) ((cap i j).shrink 1) :=
  ⟨j,1,fun _ => rfl⟩

def capPass : Passport (cap i j) (sole i j) (side i j) (S.turnAct 1 i).gd :=
  vertexPassport (S.room 1 i) (one_pos.trans_le S.le_throttle)
    (cap_seat i j) (sole_seat i j) (d:=1) (by simp) (drop i j).shrink_le

def solePass : Passport (sole i j) ((cap i j).shrink 1) (side i j) (S.turnAct 1 i).gd :=
  vertexPassport (S.room 1 i) (one_pos.trans_le S.le_throttle)
    (sole_seat i j) (sub_seat i j) (d:=1) (by simp)
    ((drop i j).reverse (step i j).grRank_le).shrink_le

variable {l : ℕ∞} (h : S.Fits 1 l)
    {A : R.Alg} [PerfectRing A R.p]

lemma cap_lat (x : S.atlas l A) :
    (cap i j).atPt ((side i j).app ((S.run h ≫ S.slot 1 i).app x)) =
      Lat.ofFrame ((dress h i x).crown j) := by
  change (cap i j).atPt ((chain.edge _ _ _ j).app
    ((S.run h ≫ S.locate 1 i).app x)) = _
  rw [dress_steps, ← Profile.VertexData.crown_steps]
  exact lat.lattice_pt _

lemma sole_lat (x : S.atlas l A) :
    (sole i j).atPt ((side i j).app ((S.run h ≫ S.slot 1 i).app x)) =
      Lat.ofFrame ((dress h i x).heel j) := by
  change (sole i j).atPt ((chain.edge _ _ _ j).app
    ((S.run h ≫ S.locate 1 i).app x)) = _
  rw [dress_steps, ← Profile.VertexData.heel_steps]
  exact congrArg (shrinkBy _) (lat.lattice_pt _)

open Profile.VertexData

def capPillar :
    (capPass i j).Pillar (pathMap h i) ((window i j).high.pull (S.forgetMap h.le)) where
  frame x := (dress h i x).crown j
  top x := cap_lat i j h x
  erase x k hk := by rw [sole_lat]; exact crown_erase _ j k hk
  map f x := by rw [map_crown, dress_map]
  move e := by
    obtain ⟨g,m,⟨b,r,p⟩,_⟩ := ticket h i j e
    exact ⟨_,b, ⟨g,m,rfl⟩,r,fun u v => p u v⟩

def solePillar :
    (solePass i j).Pillar (pathMap h i) ((window i j).low.pull (S.forgetMap h.le)) where
  frame x := (dress h i x).heel j
  top x := sole_lat i j h x
  erase x k hk := by
    change _ ∈ (shrinkBy 1 ((cap i j).atPt _)).sub
    rw [cap_lat]
    exact heel_erase _ j k (not_not.mp hk)
  map f x := by rw [map_heel, dress_map]
  move e := by
    obtain ⟨g,m,_,⟨b,r,p⟩⟩ := ticket h i j e
    refine ⟨_,b,⟨g,m,rfl⟩,r,fun u v => Eq.trans ?_ (p u v)⟩
    exact (window i j).match_diag _ (iff_of_false u.property v.property)

lemma card_high : Fintype.card
    {k // ((S.profile i).step (.inl j)).High (foot i j) k} = (step i j).grRank := by
  rw [← Nat.card_eq_fintype_card]
  exact (step i j).card_high_grRank

/-- A lift of a raw bundle to traffic, lying over a prescribed ordinary bundle. -/
def Covers (E : QC (S.uTrim 1)) (F : EQC (S.gd 1)) : Prop :=
  ∃ T : EQC (S.traffic 1), Nonempty (T.val ≅ E) ∧
    ∀ {l : ℕ∞} (h : S.Fits 1 l), Nonempty
      ((EQC.pull (S.forgetMap h.le)).obj F ≅ (EQC.pull (S.runMap h)).obj T)

lemma collapse {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y} {I : GD Z}
    {f : X ⟶ Y} {g : Y ⟶ Z} (F : G.Map H f) (G' : H.Map I g) (E : EQC I) :
    (EQC.pull F).obj ((EQC.pull G').obj E) = (EQC.pull (F.trans G')).obj E := rfl

lemma covers_of_pillars
    {X : Space R.k} [PerfectLocal R.p X]
    {G : GD X} {s : GhostSystem R.p G R.n} {L M : s.Lat} (e : M ≤ L)
    {f : S.ret 1 i ⟶ X} (P : Passport L M f (S.turnAct 1 i).gd)
    {D : Fin R.n → Prop} [DecidablePred D] (C : (S.gd 1).Coin {k // D k})
    (p : ∀ {l} (h : S.Fits 1 l), P.Pillar (pathMap h i) (C.pull (S.forgetMap h.le)))
    (r : (L.cell M e).HasRank (Fintype.card {k // D k})) :
    Covers ((QC.pull (S.slot 1 i ≫ f)).obj (L.cell M e)) C.eqc := by
  refine ⟨(EQC.pull (S.slotMap 1 i)).obj (P.descend e), ⟨Iso.refl _⟩, fun h => ?_⟩
  rw [← GD.Coin.pull_eqc, collapse, ← pathMap]
  exact (p h).nonempty_iso e r

lemma covers_cap :
    Covers ((QC.pull (sideOn i j)).obj (quotient ..)) (window i j).high.eqc := by
  refine covers_of_pillars i (drop i j).le (capPass i j) (window i j).high (capPillar i j) ?_
  rw [card_high]
  exact quotient_rank ..

lemma covers_sole :
    Covers ((QC.pull (sideOn i j)).obj (floor ..)) (window i j).low.eqc := by
  refine covers_of_pillars i (drop i j).shrink_le (solePass i j)
    (window i j).low (solePillar i j) ?_
  rw [Fintype.card_subtype_compl,card_high,Fintype.card_fin]
  exact floor_rank ..

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Stile
