module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumWord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumCol
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Shift
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RenovateCol
import OAI.NumberTheory.Langlands.CohNat

/-!
# Groove for a permutation of word slots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} {X Y Z W : C}

omit [Tensor C] in
lemma Tab.onRel (a : Tab X Y) (b : Tab Z W)
    {x : IsoA X Z} {y : IsoA Y W} (m : IsoA a.T b.T)
    (h : a.f ≫ₐ x.hom = m.hom ≫ₐ b.f)
    (k : a.g ≫ₐ y.hom = m.hom ≫ₐ b.g) :
    OnRel x y a.rel b.rel := by
  intro u v
  rw [Tab.holds,Tab.holds]
  constructor
  · rintro ⟨t,p,q⟩
    obtain ⟨s,rfl⟩ := m.hom_epic t
    exact ⟨s,x.hom_monic (by rw [← Mor.seq_apply,h,Mor.seq_apply,p]),
      y.hom_monic (by rw [← Mor.seq_apply,k,Mor.seq_apply,q])⟩
  · rintro ⟨s,rfl,rfl⟩
    exact ⟨m.hom s,by rw [← Mor.seq_apply,← h,Mor.seq_apply],
      by rw [← Mor.seq_apply,← k,Mor.seq_apply]⟩

variable {w v : Tree} (p : w.pos ≃ v.pos)

lemma boxRoute (l : w.pos → ι) (r : v.pos → ι) (k : ∀ i, r (p i) = l i)
    (a : ι → Tab X Y) :
    OnRel (Tree.reindex p X) (Tree.reindex p Y)
      (boxTab a w l).rel (boxTab a v r).rel := by
  let e : Ctx.Iso (α := ι) ⟨w.shape,l⟩ ⟨v.shape,r⟩ := ⟨p,k⟩
  have q (Z : C) : Tree.reindex p Z = e.coh (fun _ => Z) :=
    e.coh_relabel (fun _ => ()) (fun _ => Z)
  rw [q,q]
  exact Tab.onRel _ _ (e.coh (fun i => (a i).T))
    (e.coh_nat (fun i => (a i).f)) (e.coh_nat (fun i => (a i).g))

variable [Fintype ι] [LinearOrder ι]

lemma Drum.crateRoute (d : Drum S ι X Y) (i) :
    OnRel (Tree.reindex p X) (Tree.reindex p Y)
      (d.crate w i).rel (d.crate v (Tree.route p i)).rel :=
  boxRoute p _ _ (by intro j; simp [Tree.axis_route]) _

attribute [local instance_reducible] Sheet.col
variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]

lemma word_recut (s : Sheet S X) (c : Col) :
    Recut ((s.word w).col c) ((s.word v).col c)
      (c.iso (Tree.reindex p X)) (keysRoute s p).symm := by
  obtain ⟨e,k,r⟩ := word_renovate s p
  rw [← r]
  exact (k.col c).recut

lemma Drum.Good.reindex {d : Drum S ι X Y} (h : d.Good) (c : Col) :
    Groove ((d.word w).col c) ((d.word v).col c) (c.iso (Tree.reindex p Y))
      (keysRoute d.s p).symm (Tree.route p) where
  rebill i := by
    change Rebill _ _ ((c.grade (d.word w).g).cut _) ((c.grade (d.word v).g).cut _) _ _
    rw [copyRel.grade,copyRel.grade]
    have u := (h.contains w i).col (h.word w).board c
    have z := (h.contains v (Tree.route p i)).col (h.word v).board c
    exact ((word_recut p d.s c).rebill u.small ((d.crateRoute p i).col c)).expand
      ((h.word w).board.col c) ((h.word v).board.col c) u z

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
