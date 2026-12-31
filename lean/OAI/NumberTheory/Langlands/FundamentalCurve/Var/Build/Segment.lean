module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Board.Batch
import OAI.NumberTheory.Langlands.Ctx.Iso.IsoTrivial

/-!
# Splitting coin cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable [Ready t] {ι κ ν τ : Type}
variable {I : Type} [Serre.Available.{0}] {U : UFrame I}
variable {W X Y Z : World R U}
variable {d : I → Deck t}

abbrev cells {α : Type} (a : α) (s : Shape) : Ctx α := ⟨s,fun _ ↦ a⟩

namespace Board
open Sum
variable (p : Board d ι X) (w : Shape)

private lemma pair_one (r : Ctx Unit) (f : ((Ctx.leaf ()).pair r).Iso (cells () w)) :
    (p.pair (p.copies r.shape)).Move (p.copies w) (f.coh (fun _ ↦ X))
      (((Equiv.sumCongr (Equiv.punitProd ι).symm (.refl _)).trans
        (Equiv.sumProdDistrib ..).symm).trans (f.equiv.prodCongr (.refl _))) := by
  obtain ⟨s,g,h⟩ := p.copies_coh f
  refine ⟨s,g,?_⟩
  rintro i (a|⟨x,a⟩)
  · exact h i (.inl (),a)
  · exact h i (.inr x,a)

lemma segment (j : w.pos) :
    ∃ (s : Shape) (f : ((Ctx.leaf X).pair (cells X s)).Iso (cells X w))
      (e : (ι ⊕ s.pos × ι) ≃ w.pos × ι),
      (p.pair (p.copies s)).Move (p.copies w) (f.coh id) e ∧ f (inl ()) = j ∧
        (∀ i, e (inl i) = (j,i)) ∧ ∀ k i, e (inr (k,i)) = (f (inr k),i) := by
  obtain ⟨r,f,h⟩ := (Emb.leaf (cells () w) j).split
  let c : Unit → World R U := fun _ ↦ X
  refine' ⟨r.shape,(Iso.relabelPair _ r c).trans (f.relabel c),_,?_,h (),?_,?_⟩
  rotate_left
  · rw [Iso.coh_trans,Iso.coh_relabelPair,Iso.coh_relabel,IsoA.refl_trans]
    exact p.pair_one w r f
  · exact fun i ↦ Prod.ext (h ()) rfl
  · intros; rfl

lemma segment_pair {j k : w.pos} (n : j ≠ k) :
    ∃ (s : Shape)
      (f : (((Ctx.leaf X).pair (Ctx.leaf X)).pair (cells X s)).Iso (cells X w))
      (e : ((ι ⊕ ι) ⊕ s.pos × ι) ≃ w.pos × ι),
      ((p.pair p).pair (p.copies s)).Move (p.copies w) (f.coh id) e ∧
      f (inl (inl ())) = j ∧ f (inl (inr ())) = k ∧
      (∀ i, e (inl (inl i)) = (j,i)) ∧ ∀ i, e (inl (inr i)) = (k,i) := by
  obtain ⟨s,f,e,m,h,r,b⟩ := p.segment w j
  obtain ⟨_ | l,rfl⟩ := f.equiv.surjective k
  · exact (n h.symm).elim
  obtain ⟨t,g,a,q,o,z,_⟩ := p.segment s l
  refine ⟨t, (Iso.assoc ..).trans (((Iso.refl _).pair g).trans f),
    (Equiv.sumAssoc ..).trans ((Equiv.sumCongr (.refl _) a).trans e),?_,h,?_,r,?_⟩
  · rw [Iso.coh_trans,Iso.coh_assoc,Iso.coh_trans,Iso.coh_pair,Iso.coh_refl]
    exact (Move.assoc ..).trans (((Move.refl _).pair q).trans m)
  · exact congrArg (fun l ↦ f (inr l)) o
  · intro i
    change e (inr (a (inl i))) = _
    rw [z,b]

end Board
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
