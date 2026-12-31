module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bridge.Board
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Local descent along a Bridge

One target aperture cut is said to descend to a source batch if it paints with
some source subobject through a link. This property propagates across links
and along pinned paths just from Live on target. With asynchronous stability
there it also propagates across different years and pins at fixed fare and charge.
Finally it is stable under taking summands in a loose sense.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

namespace Bridge

open Stereo

private lemma reconstruct {C : Ac} [Abel C] {x y : C} {S : Sb x} {T : Sb y}
    {f g : Mor x y} {j k : Mor y x}
    (sf : f.push S ≤ T) (sg : g.push S ≤ T) (sj : j.push T ≤ S) (sk : k.push T ≤ S)
    (e : (j ≫ₐ f) + (k ≫ₐ g) = aid y) :
    f.push S ⊔ g.push S = T := by
  refine le_antisymm (sup_le sf sg) ?_
  intro v hv
  have x : j v ∈ S := sj (Mor.mem_push.mpr ⟨v,hv,rfl⟩)
  have y : k v ∈ S := sk (Mor.mem_push.mpr ⟨v,hv,rfl⟩)
  refine Sb.mem_sup.mpr ⟨_,Mor.mem_push.mpr ⟨_,x,rfl⟩,_,Mor.mem_push.mpr ⟨_,y,rfl⟩,?_⟩
  rw [← Mor.seq_apply, ← Mor.seq_apply, ← Mor.add_apply, e, Mor.aid_apply]

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}
variable {a' : Batch x.M.N} {b' : Batch y.M.N}
variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)

variable {z : Z} {r : Chest y Z} {W : Qty → Prop}

def Descends (G : Bridge B) (r : Chest y Z) (z : Z) (q : Qty) (a : Batch x.M.N) :=
  ∃ b s, G.link a b s ∧ ∃ S, Paints B.L B.R s S (r.k q b z)

variable {G}
include X

lemma descends_zero (u : Ship x q a w d c) (h : ¬ 0 < c) :
    G.Descends r z q a := by
  obtain ⟨b,s,l⟩ := G.full (X.sound u)
  refine ⟨_,_,l,⊥,?_⟩
  have h0 : len _ (B.R (Value y b)) = 0 := by
    refine le_antisymm ?_ ((len _).nonneg _)
    rw [← (len _).iso s, G.left.len_eq, X.worth.price u]
    exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (X.pos u.white).le
  have := sb_vanish h0
  exact Subsingleton.elim _ _

include Y

lemma Descends.move (p : Punt x)
    {t : Twin} (A : Async y.hedge.st t r W) (wh : W q)
    (u : Carrier x q c a) (u' : Carrier x q c a')
    (h : G.Descends r z q a) : G.Descends r z q a' := by
  obtain ⟨_,_,v⟩ := u
  obtain ⟨_,_,v'⟩ := u'
  obtain ⟨i,path⟩ := p v v'
  obtain ⟨_,_,l,S,k⟩ := h
  obtain ⟨_,_,l'⟩ := G.full (X.sound v')
  have sn : ∀ a, Swarm x.hedge.st q a → Sound x a :=
    fun _ n => Geo.sound_shoal n.toShoal (X.cal.hasRoom n)
  obtain ⟨_,w,o⟩ := G.current _ (Tandem _ _ {t.x} {t.y} q) sn
    (by
      intro _ _ _ n g
      obtain ⟨holds,e⟩ := G.over (sn _ n) g
      exact G.follow.tandem e (X.cal.tandem n _ _) holds)
    (Current.mono (fun _ => trivial) (fun _ n => n) path) l l'
  have k := k.push G.left.exact G.right.exact o
  rw [A wh (G.ship X Y v l) (G.ship X Y v' l') w] at k
  exact ⟨_,_,l',_,k⟩

variable [GeneralizedBooleanAlgebra Z]

lemma descend_path (R : Live y.hedge.st r W) (wh : W q)
    {i} (w : Skiff x q c a a' i)
    (h : G.Descends r z q a) :
    ∃ S, ∀ b s, G.link a' b s → Paints B.L B.R s S (r.k q b z) := by
  obtain ⟨_,_,l,S,k⟩ := h
  refine ⟨i.hom.push S,fun _ _ l' => ?_⟩
  obtain ⟨_,v,o⟩ := G.skiff X Y w l l'
  have k := k.push G.left.exact G.right.exact o
  rwa [R.skiff wh v] at k

lemma Descends.path (R : Live y.hedge.st r W) (wh : W q)
    {i} (w : Skiff x q c a a' i)
    (h : G.Descends r z q a) : G.Descends r z q a' := by
  obtain ⟨_,p⟩ := descend_path X Y R wh w h
  obtain ⟨_,_,u⟩ := w.ends.2
  obtain ⟨_,_,l⟩ := G.full (X.sound u)
  exact ⟨_,_,l,_,p _ _ l⟩

lemma Descends.all_links (R : Live y.hedge.st r W) (wh : W q)
    (u : Ship x q a w d c) (h : G.Descends r z q a) :
    ∃ S, ∀ b s, G.link a b s → Paints B.L B.R s S (r.k q b z) :=
  descend_path X Y R wh (Skiff.refl ⟨_,_,u⟩) h

local notation "eval" => mealMap x.U x.v.lamp

variable {c' : ℝ}

/-- Pulled cuts in the common Heart respect old tapes too, via fraction transport. -/
private lemma sends (R : Live y.hedge.st r W) (wh : W q)
    (u : Ship x q a w d c) (u' : Ship x q a' w d c')
    {s t} (l : G.link a b s) (l' : G.link a' b' t) (z : Z)
    (f : Tape x.M a a') :
    (B.L.map (eval f)).push (s.inv.push (B.R.sub (r.k q b z))) ≤
      t.inv.push (B.R.sub (r.k q b' z)) := by
  obtain ⟨d,n,i,m,k⟩ := G.lift (X.sound u) (X.sound u') l l' f
  have v := G.ship X Y u l
  have v' := G.ship X Y u' l'
  obtain ⟨_,R,_⟩ := R
  rw [← t.hom_isIso.monic.push_le_push]
  rw [← Mor.seq_push,k,Mor.seq_push]
  rw [← Mor.seq_push s.inv s.hom,s.inv_hom,Mor.aid_push,
    ← Mor.seq_push t.inv t.hom,t.inv_hom,Mor.aid_push]
  rw [← G.right.exact.sub_push]
  apply B.R.sub_mono
  have e := R.sends wh v wh v le_rfl (.of_forall fun _ => le_rfl) d z
  rw [m] at e
  rw [Mor.seq_push,stable_inv i _ e]
  exact R.sends wh v wh v' le_rfl (.of_forall fun _ => le_rfl) n z

lemma Descends.double (R : Live y.hedge.st r W) (wh : W q)
    (u : Ship x q a w d c) (u' : Ship x q a' w d c')
    (h : G.Descends r z q a)
    {f g : Tape x.M a a'} {j k : Tape x.M a' a}
    (e : (eval j ≫ₐ eval f) + (eval k ≫ₐ eval g) = aid _) :
    G.Descends r z q a' := by
  obtain ⟨_,s,l,S,p⟩ := h
  obtain ⟨_,t,l'⟩ := G.full (X.sound u')
  have recEq := reconstruct (sends X Y R wh u u' l l' z f)
    (sends X Y R wh u u' l l' z g)
    (sends X Y R wh u' u l' l z j)
    (sends X Y R wh u' u l' l z k) (by
      rw [← AF.map_seq, ← AF.map_seq, ← AF.map_add, e, AF.map_aid])
  rw [← p, ← Mor.seq_push s.hom s.inv, s.hom_inv, Mor.aid_push] at recEq
  refine ⟨_,_,l',(eval f).push S ⊔ (eval g).push S,?_⟩
  rw [Paints,G.left.exact.sub_sup,G.left.exact.sub_push,G.left.exact.sub_push]
  rw [recEq, ← Mor.seq_push, t.inv_hom, Mor.aid_push]

end Bridge

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
