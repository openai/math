module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Bureau
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness

/-!
Birth of charge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open Peak PIT Supply Lab Wall
open _root_.CategoryTheory DG Shuttle Filter

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  {p : Duo x y v} {w : Kiosk B}

namespace Kiosk


section Spread

variable {ι S' : Type} [SmallCategory S'] [Preadditive S'] [Linear ℚ S']
    (T : Test ι) (d : S' → T.Packet → Prop)
    {H : Heart} {N : Mint H}
    (F : Pad d ⥤ H.C)

@[instance_reducible]
def tap (D : DGCat.{0}) : (T.Rep D).Obj ⥤ T.Packet ⥤ D.Obj :=
  underlying T.T D ⋙ (CategoryTheory.Functor.whiskeringLeft _ _ _).obj T.gen

@[instance_reducible]
def record {D : DGCat.{0}} (G : Enh (cpx S') (T.Rep D)) : Pad d ⥤ D.Obj :=
  Pad.asPad d (tap T D) ((atGens _).obj G)

lemma record_seed {D : DGCat.{0}} (G : Enh (cpx S') (T.Rep D))
    {s t : S'} {x} (hs : d s x) (ht : d t x) (f : s ⟶ t) :
    (record T d G).map (X := ⟨s,x,hs⟩) (Y := ⟨t,x,ht⟩) ⟨f,𝟙 _⟩ =
    atV (G.h.map ((cpx.ι _).map f)) (T.gen.obj x) :=
  Pad.asPad_col (tap T D) ((atGens _).obj G) hs ht f

lemma record_packet {D : DGCat.{0}} (G : Enh (cpx S') (T.Rep D))
    {s x y} (hx : d s x) (hy : d s y) (f : x ⟶ y) :
    (record T d G).map (X := ⟨s,x,hx⟩) (Y := ⟨s,y,hy⟩) ⟨𝟙 _,f⟩ =
    (G.ob ((cpx.ι _).obj s)).h.map (T.gen.map f) :=
  Pad.asPad_row (tap T D) ((atGens _).obj G) hx hy f

variable [RoofLaw] [CoinLaw]

lemma pagePossible (n : N.Good 1) (g : T.Resolves)
    (b : T.Reading H.C) (u : b.Valid) (h : T.Tail b.dom) :
    T.curtain.Possible b.dom (b.eval ⋙ N.up) := by
  obtain ⟨X,e⟩ := Test.Reading.realize g n b u h
  refine ⟨X, ⟨eqToIso ?_⟩⟩
  change FullDom.inc _ ⋙ (T.curtain.view _).obj X = _
  rw [T.curtain_view_obj]
  exact e

omit [CoinLaw] in
lemma spread (g : T.Resolves) (j : Wide d) (l : ∀ s, T.Tail (d s))
    (b : Pad.Bi F)
    (h : ∀ s, T.curtain.Possible (d s) ((Pad.row d s ⋙ F) ⋙ N.up)) :
    ∃ G, Nonempty (record T d G ≅ F ⋙ N.up) := by
  let r : Aisle S' := ⟨_,_,T.curtain,d⟩
  have a : r.Valid := ⟨j,T.high,fun q u => (g q u).curtain,l⟩
  have t : Pad.Bi (F ⋙ N.up) :=
    ⟨fun s => by
      have := b.row s
      exact inferInstanceAs (((Pad.row d s ⋙ F) ⋙ N.up).Additive),
     fun x => by
      have := b.col x
      exact inferInstanceAs (((Pad.col d x ⋙ F) ⋙ N.up).Additive)⟩
  have q : Quiet (F ⋙ N.up) (F ⋙ N.up) := fun x y =>
    Metal.ok.noNeg (N.lift (F.obj x)).2 (N.lift (F.obj y)).2
  obtain ⟨G,k⟩ := a.possible t q h
  change Nonempty (Pad.asPad d (T.curtain.view _) _ ≅ _) at k
  rw [T.curtain_view] at k
  exact ⟨G,k⟩

end Spread

variable {z : Stamp B} {a : v.Bids} {P : High v} {R : Crown v} {N : Mint R.heart}

namespace Ready

variable (u : w.Ready p) (f : w.Sibling (v := v) z) (c : w.Credit (x := x) (y := y) a P R)
  (e : w.Echo)
  {G : Enh (cpx w.Seed) ((v.test a).Rep N.metal.C)}

def restore
    (k : record (v.test a) (w.LitPair p a z) G ≅ u.page f c e ⋙ N.up) :
    w.Origin p a R z N G where
  iso s q h := k.app ⟨s,q,h⟩
  seed {s t} q hs ht σ g m := by
    have eq := k.hom.naturality (X := ⟨s,q,hs⟩) (Y := ⟨t,q,ht⟩) ⟨g,𝟙 q⟩
    rw [record_seed, Functor.comp_map, page_col, u.send_eq f c e hs ht m] at eq
    exact eq
  packet s q d hq hd g m := by
    have eq := k.hom.naturality (X := ⟨s,q,hq⟩) (Y := ⟨s,d,hd⟩)
      ⟨𝟙 s, (v.edict a).program.arrow q d g⟩
    rw [record_packet, Functor.comp_map, page_row, entry, (u.proper f c s).arrow hq hd m] at eq
    exact eq

variable [RoofLaw] [CoinLaw]
include u f c e

theorem birth (n : N.Good 1)
    (valid : ∀ s, (Reader.page (u.proper f c s)).Valid) :
    ∃ G, Nonempty (w.Origin p a R z N G) := by
  obtain ⟨_,t⟩ := c.rich
  have tail := u.lit_tail f c.basic
  have row (s) : (v.test a).curtain.Possible (w.LitPair p a z s)
      ((Pad.row _ s ⋙ u.page f c e) ⋙ N.up) := by
    rw [page_eval]
    exact pagePossible (v.test a) n t.resolves _ (valid s) (tail s)
  obtain ⟨G,⟨k⟩⟩ := spread _ _ _ t.resolves u.lit_wide tail (u.page_bi f c e) row
  exact ⟨G,⟨restore u f c e k⟩⟩

end Ready
end Kiosk
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
