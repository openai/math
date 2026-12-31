module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Lined
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Voice in a lined program -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner

open DG Filter
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {s : F.Setting} [Serre.Available.{0}]
  {l : F.Liner s} {L : Lab ι} {m : Seal.Mode}
  [Rollout.Tools]

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
variable {C : DGCat.{0}} [Stable C] {G : F.seeds.Rep C.Obj}
set_option backward.isDefEq.lazyProjDelta false

namespace Tracks
variable (t : l.Tracks) {sc : Scan G F.roll} (d : sc.Detects F.bill.test.high)
include t d

lemma spoken {x y f a} (w : F.hedge.Spoke (G).trace (x:=x) (y:=y) f a) :
    ∀ᶠ p in F.bill.test.high, ∃ hx hy g, sc.sees (i:=x) (j:=y) p f g ∧
      l.view.map g ≫ₐ l.row y p hy = l.row x p hx ≫ₐ l.edge hx hy a := by
  induction w with
  | @edge x y e =>
    filter_upwards [d.live x,d.live y] with p hx hy
    refine ⟨hx,hy,_,d.stroke e hx hy,?_⟩
    rw [l.read_edge]
    exact t.stroke e p hx hy
  | id x =>
    filter_upwards [d.live x] with p hx
    refine ⟨hx,hx,aid _,d.refl hx,?_⟩
    rw [l.edge_id,AF.map_aid,Mor.seq_aid,Mor.aid_seq]
  | seq _ _ w v =>
    filter_upwards [w,v] with p ⟨hx,hy,g,e,h⟩ ⟨_,hz,k,q,r⟩
    refine ⟨hx,hz,g ≫ₐ k,d.seq e q,?_⟩

    rw [l.edge_seq _ hy, AF.map_seq, Mor.seq_assoc,r,← Mor.seq_assoc,h,Mor.seq_assoc]

lemma voice_scan :
    F.hedge.Voice (G).trace := by
  intro x y f g a b w z e
  refine d.eq ?_
  filter_upwards [t.spoken d w,t.spoken d z] with p ⟨hx,hy,r,h,q⟩ ⟨_,_,k,i,j⟩
  have : r = k := t.ext hy (by rw [q,j,l.same hx hy e])
  subst k
  exact ⟨r,h,i⟩

omit d in
lemma voice [CanvasLaw] {b : ℕ} (v : F.bill.studio.Valid L b) :
    F.hedge.Voice ((F.bill.scene L).gen m).trace := by
  obtain ⟨_,k⟩ := v.scan m
  exact t.voice_scan k
end Tracks
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner
