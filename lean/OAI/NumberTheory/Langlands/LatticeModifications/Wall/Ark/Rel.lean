module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
import OAI.NumberTheory.Langlands.LatticeModifications.ScoreInj

/-! Orbit relation between roots and effectiveness of the full actor on badges. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open CategoryTheory AG Space Set Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

/-- Orbit relation via a full actor. -/
def Rel (x y : RootPt Y A) : Prop := ∃ a h, x.act a h = y

lemma Rel.refl (x : RootPt Y A) : Rel x x :=
  ⟨1,Actor.fits_one _,x.act_one⟩

lemma Rel.symm {x y : RootPt Y A} (h : Rel x y) : Rel y x := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨_,h.inv,x.act_inv ..⟩

lemma Rel.trans {x y z : RootPt Y A} (h : Rel x y) (k : Rel y z) : Rel x z := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,k,rfl⟩ := k
  exact ⟨_,k.mul h,x.act_mul ..⟩

lemma Rel.map {x y : RootPt Y A} (h : Rel x y) (f : A ⟶ B) :
    Rel (x.map f) (y.map f) := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨_,h.map_zero f,(x.map_act ..).symm⟩

lemma Rel.act (x : RootPt Y A) (a h) : Rel x (x.act a h) := ⟨_,_,rfl⟩

def str (b : Badge S A) : S.RatStrings A := b.score.strings

lemma str_map (b : Badge S A) (f : A ⟶ B) :
    str (b.map f) = (str b).map f.hom.toRingHom := by
  rw [str,b.score_map,Score.strings_map]
  rfl

lemma Rel.str_eq {x y : RootPt Y A} (h : Rel x y) : str x.badge = str y.badge := by
  obtain ⟨a,h,rfl⟩ := h
  exact (x.badge.strings_act ..).symm

variable [PerfectRing A R.p] [PerfectRing B R.p]

lemma act_inj (b : Badge S A) {a a' : S.Actor ⊤ A} {h h'}
    (e : b.act a h = b.act a' h') : a = a' := by
  have u : S.rationalClutch.changeActor h = S.rationalClutch.changeActor h' := by
    funext i
    apply (b.score i).act_injective Witt.Laurent.of_injective
    dsimp only
    rw [← b.score_act,← b.score_act,e]
  have z : Changes.map (R.unjet A) a = Changes.map (R.unjet A) a' :=
    congrArg (fun (c : S.Cast _) i => (fun j => ((c i).edge j).val, (c i).close)) u
  change Changes.map (.id _) a = Changes.map (.id _) a'
  rw [← jetInv_unjet]
  exact congrArg (Changes.map (jetInv A)) z

lemma Rel.eq {x y : RootPt Y A} (h : Rel x y) (e : x.badge = y.badge) : x = y := by
  obtain ⟨a,h,rfl⟩ := h
  obtain rfl : a = 1 := act_inj x.badge (e.symm.trans x.badge.act_one.symm)
  exact x.act_one.symm

lemma str_desc {f : A ⟶ B} (hf : Function.Injective f) {b b' : Badge S A}
    (h : str (b.map f) = str (b'.map f)) : str b = str b' := by
  rw [str_map, str_map] at h
  exact RatStrings.map_injective (f := f.hom.toRingHom) hf h

lemma setBadge (x : RootPt Y A) (b : Badge S A) (e : str x.badge = str b) :
    ∃ y : RootPt Y A, Rel x y ∧ y.badge = b := by
  obtain ⟨a,h,e⟩ := Badge.exists_act e
  exact ⟨_,Rel.act x a h,e⟩

/-- Effectiveness for badge descent identifies a unique mate even before
using separatedness on special stages. -/
lemma matchBadge {f : A ⟶ B} (hf : Function.Injective f) {x y : RootPt Y A}
    (h : Rel (x.map f) (y.map f)) :
    ∃ z : RootPt Y A, Rel x z ∧ z.badge = y.badge ∧ z.map f = y.map f := by
  obtain ⟨z,hz,e⟩ := setBadge x y.badge (str_desc hf h.str_eq)
  exact ⟨z,hz,e,((hz.map f).symm.trans h).eq (congrArg (·.map f) e)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
