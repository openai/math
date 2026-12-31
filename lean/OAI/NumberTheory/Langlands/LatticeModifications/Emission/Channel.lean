module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot.Tracks
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Weft
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Square

/-!
# Dispatch through valid sector comparisons
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory
open scoped Ac

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {S : Theme I} {T : Theme J}

variable {x : Years K S} {y : Years K T} {b : U.Branch V}
variable (D : Depot K) (k : Shift x b y) (β : TempoBand U) (γ : TempoBand V)
    (A : S.Patch) (B : T.Patch) (g F : Face)

structure OnRamp (b : U.Branch V) (β : TempoBand U) (γ : TempoBand V)
    (A : S.Patch) (g F : Face) (i : S.Pad U) : Prop where
  fits : A.Fits β g F i
  time : γ.time (i.tempo.roll b)

abbrev Shift.lane := k.seam β γ (A.sector U g F) (B.sector V g F) Eq

namespace Depot

structure Channel : Prop where
  valid : ((D.send k).see (fun _ => g)).Valid (k.lane β γ A B g F)

namespace Channel

variable {D k β γ A B g F}
variable (h : D.Channel k β γ A B g F) {i i' : S.Pad U} {j j' : T.Pad V}
include h

lemma left : D.Tracks x β A g F := ⟨h.valid.left⟩
lemma right : D.Tracks y γ B g F := ⟨h.valid.right⟩

lemma has (hi : OnRamp b β γ A g F i) :
    ∃ n, (k.lane β γ A B g F).Span i (i.roll b n) := by
  have t : i.tempo.Valid := β.valid hi.fits.in_time
  have s := t.sync_roll b
  exact h.valid.fit.has_lift hi.fits ⟨hi.fits.pal,hi.fits.pal,rfl,rfl⟩ hi.time s

lemma boards (hi : OnRamp b β γ A g F i) : k.Boarded B i (k.board B i) := by
  obtain ⟨n,s⟩ := h.has hi
  exact Classical.epsilon_spec (p := k.Boarded B i) ⟨n,s.right.works,s.lifts⟩

lemma span (hi : OnRamp b β γ A g F i) {n} (p : k.Boarded B i n) :
    (k.lane β γ A B g F).Span i (i.roll b n) := by
  obtain ⟨_,s⟩ := h.has hi
  exact ⟨hi.fits,⟨s.right.toLayout,p.ok⟩,rfl,s.card,p.links⟩

lemma square (hi : OnRamp b β γ A g F i) (hi' : OnRamp b β γ A g F i')
    {n n'} (p : k.Boarded B i n) (q : k.Boarded B i' n') (l : i.tempo ≤ i'.tempo) :
    CommSq (D.walk x A g F i i')
      ((D.send k).move g i.data n) ((D.send k).move g i'.data n')
      (D.walk y B g F (i.roll b n) (i'.roll b n')) := by
  rw [h.left.eq hi.fits hi'.fits l, h.right.eq (h.span hi p).right
    (h.span hi' q).right (Tempo.roll_mono b l)]
  exact h.valid.square (h.span hi p) (h.span hi' q) l (Tempo.roll_mono b l)

lemma pre (hi : OnRamp b β γ A g F i) (hi' : OnRamp b β γ A g F i')
    {n'} (q : k.Boarded B i' n') (l : i.tempo ≤ i'.tempo)
    (hj : B.Fits γ g F j) (s : i'.tempo.roll b ≤ j.tempo) :
    D.walk x A g F i i' ≫ (D.send k).move g i'.data n' ≫
      D.walk y B g F (i'.roll b n') j = D.dispatch k B g F i j := by
  rw [← Category.assoc, (h.square hi hi' (h.boards hi) q l).w, Category.assoc]
  exact congrArg ((D.send k).move g i.data _ ≫ ·)
    (h.right.comp (h.span hi (h.boards hi)).right
      (h.span hi' q).right hj (Tempo.roll_mono b l) s)

lemma eq (hi : OnRamp b β γ A g F i) {n} (p : k.Boarded B i n)
    (hj : B.Fits γ g F j) (s : i.tempo.roll b ≤ j.tempo) :
    D.dispatch k B g F i j =
      (D.send k).move g i.data n ≫ D.walk y B g F (i.roll b n) j := by
  have e : D.walk x A g F i i = 𝟙 _ := h.left.id hi.fits
  rw [← h.pre hi hi p le_rfl hj s,e,Category.id_comp]

lemma src (hi : OnRamp b β γ A g F i) (hi' : OnRamp b β γ A g F i') (l : i.tempo ≤ i'.tempo)
    (hj : B.Fits γ g F j) (s : i'.tempo.roll b ≤ j.tempo) :
    D.walk x A g F i i' ≫ D.dispatch k B g F i' j = D.dispatch k B g F i j :=
  h.pre hi hi' (h.boards hi') l hj s

lemma tgt (hi : OnRamp b β γ A g F i) (hj : B.Fits γ g F j) (s : i.tempo.roll b ≤ j.tempo)
    (hj' : B.Fits γ g F j') (l : j.tempo ≤ j'.tempo) :
    D.dispatch k B g F i j ≫ D.walk y B g F j j' = D.dispatch k B g F i j' := by
  unfold dispatch
  rw [Category.assoc]
  exact congrArg ((D.send k).move g i.data _ ≫ ·)
    (h.right.comp (h.span hi (h.boards hi)).right hj hj' s l)

end Channel
end Depot
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
