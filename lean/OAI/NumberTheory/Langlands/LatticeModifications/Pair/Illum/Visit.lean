module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Motion
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Crossfade

/-! # Running along a walk at constant visibility -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open _root_.CategoryTheory Travel DG
variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable (f : Starlight) (U : UFrame I) (F : Face) (c : Seal.Mode) (s : ℕ → ℕ)
local notation "D" => bareDepot f.K c
local notation "Y" => f.years I
local notation "O(" m ")" => f.bare U F m c
local notation "V(" m ")" => Lab.Venue.C (Depot.Venue D U Y F m)
local notation "A(" m ")" => StarFinder f U F m c

structure Visit (m n : f.records I) (d : V(m) ⟶ V(n)) : Prop where
  src : Daytime f U F m c s
  tgt : Daytime f U F n c s
  visual : ∃ p : Flick O(m) O(n) d, ∀ (a : A(m)) (b : A(n))
    (i : O(m).all.Eye) (j : O(n).all.Eye),
    i.w = j.w → p.reel.Visual (a.focus.Γ i.p) (b.focus.Γ j.p)

namespace Visit
variable {f U F c s} {m n k : f.records I}
variable {d : ((bareDepot f.K c).Venue U (f.years I) F m).C ⟶
    ((bareDepot f.K c).Venue U (f.years I) F n).C}
local notation "R" => Visit f U F c s

lemma seq {e : V(n) ⟶ V(k)} (h : R m n d) (l : R n k e) : R m k (d ≫ e) := by
  obtain ⟨p,hp⟩ := h.visual
  obtain ⟨q,hq⟩ := l.visual
  refine ⟨h.src,l.tgt,p.seq q,?_⟩
  intro a z i j w
  obtain ⟨b⟩ := h.tgt.find
  have ok : O(n).all.Allows i.w i.fee := ⟨i.ok.live,trivial⟩
  obtain ⟨u,e,_⟩ := (h.tgt.movie b).wide ok
  obtain ⟨v⟩ := hp a b i u e.symm
  obtain ⟨t⟩ := hq b z u j (e.trans w)
  exact ⟨v.trans (t.pre _)⟩


lemma back [inst : IsIso d] (h : R m n d) : R n m (inv d) := by
  obtain ⟨p,hp⟩ := h.visual
  obtain ⟨q,_,u,_⟩ := @Flick.turn _ _ _ _ _ _ _ _ _ _ _ p inst
  exact ⟨h.tgt,h.src,q,fun a b i j w => Matinee.visual_back (hp b a j i w.symm) u⟩

variable [CoreLaw] [MotionLaw] {p : (f.years I).Buttons}
variable (bf : f.W.Inert)
include bf

lemma incl (h : (Y).Incl U p s F m n 1) : R m n ((D).incl U Y F m n) := by
  let r : Crossing f U :=
    ⟨F,m,F,n,p,s,c,_,_,h.src.choose_spec,h.tgt.choose_spec,h.aug,(h.tgt.gate D).admits⟩
  obtain ⟨path,hm⟩ := MotionLaw.entry r
  refine ⟨CoreLaw.day bf r.old c,CoreLaw.day bf r.new c,path,?_⟩
  intro a b i j w
  obtain ⟨_,_,v,_⟩ := hm a b i j _ w rfl
  exact ⟨v⟩

lemma step (h : (D).Step U Y p s F m n k d) : R m n d := by
  have := h.iso
  have v := (incl bf h.left).seq (incl (c := c) bf h.right).back
  rwa [← h.eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at v


variable (l : (bareDepot f.K c).BasicLaw)
include l

lemma refl (h : (Y).Grown U p s F m) : R m m (𝟙 _) := by
  rw [← l.base.enter_id h]
  exact incl bf h.refl

variable [Theme.GrowLaw]
variable {β : TempoBand U} {A : (f.S.theme I).Patch} {G : Face}
variable {i j : (f.S.theme I).Pad U}

lemma walk (h : (Y).Ground β p s A F G) (hi : A.Fits β F G i) (hj : A.Fits β F G j)
    (a : i.tempo ≤ j.tempo) :
    R i.data j.data ((D).walk Y A F G i j) := by
  refine Tram.Road.rec (motive := fun u v e _ => R u.data v.data e)
    (refl := fun hi => refl bf l (h.grown hi))
    (edge := ?_) (symm := ?_) (trans := ?_) ((h.tracks l).road hi hj a)
  · intro _ _ _ t
    rw [← (h.tracks l).edge t]
    exact step bf (h.step l t)
  · intro _ _ _ e _ _ v
    exact v.back (inst := e)
  · exact fun _ _ v w => v.seq w

end Visit

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
