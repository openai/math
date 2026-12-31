module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Factory

/-!
# Bank syntax
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


structure Fixture (T : Tray) (F : Face) (j : Job) (b : Bank)
    (A C : Tokens) (m : Marker) : Prop where
  first : Box F T.kit j.R A
  second : TestWord F T.kit j.R C m
  plain : C.Plain
  disj : Disjoint A C
  fits : b.Fits T.kit C m
  before : T.kit.Before A b.union
  count : j.count ≤ b.n

namespace Fixture

variable {T : Tray} {F : Face} {j : Job} {b : Bank}
    {A C X : Tokens} {m : Marker}
    (g : Fixture T F j b A C m)

def badgeCore (m : Marker) (b : Bank) := m.word ∪ b.union

include g

lemma npos : 0 < b.n := ((j.t.pos _ _ _ j.Lpos j.epos j.dpos).2.2).trans_le g.count

lemma total : TestWord F T.kit j.R' (A ∪ C) m :=
  g.fits.total g.first g.second g.disj g.before g.npos

lemma faster : Disjoint m.word b.union := g.fits.2.2.disjoint.symm

lemma principal (x : Principal A X) : Fixture T F j b X C m :=
  ⟨g.first.principal x,g.second,g.plain,g.disj.mono_left x.subset,g.fits,
    g.before.mono x.subset Subset.rfl,g.count⟩

lemma core_sub : badgeCore m b ⊆ C := union_subset g.second.marked.subset g.fits.2.1

lemma core : Fixture T F j b A (badgeCore m b) m := by
  refine ⟨g.first, ?_,g.plain.mono g.core_sub,g.disj.mono_right g.core_sub,
    ⟨g.fits.1,subset_union_right,g.fits.2.2⟩,g.before,g.count⟩

  have w : (badgeCore m b).width = 0 := by
    rw [badgeCore,Tokens.width_union g.faster,Marker.width,Bank.width,add_zero]
  refine ⟨⟨g.core_sub.trans g.second.valid,g.second.fits.mono g.core_sub,
    w.symm ▸ Face.supports_zero _, by rw [w]; exact fun _ => le_rfl, ?_⟩,
    g.second.marked.mono g.core_sub subset_union_left,g.second.slots⟩
  intro s; simpa [Tokens.widthR,w] using j.pos.le

variable (i : Fin b.n)

lemma left : TestWord F T.kit j.R (A ∪ b.word i) (b.mark i) :=
  g.fits.marked g.first g.second g.before i

lemma word_sub : b.word i ⊆ C := (b.subset i).trans g.fits.2.1

lemma width : (C \ b.word i).width = C.width := by
  rw [Tokens.width_sdiff (g.word_sub i),Bank.word,Marker.width,sub_zero]

lemma right : TestWord F T.kit j.R (C \ b.word i) m :=
  g.second.same sdiff_subset (g.width i)
    (fun _ s => mem_sdiff.mpr ⟨g.second.marked.subset s,
      fun k => disjoint_left.mp g.faster s (b.subset i k)⟩)

lemma margin (k : Margin F j.d C) : Margin F j.d (C \ b.word i) := by
  unfold Margin Tokens.widthR
  rw [g.width]; exact k

lemma rp : (C \ b.word i).Plain := g.plain.mono sdiff_subset

lemma cat : CatWords (A ∪ b.word i) (C \ b.word i) (A ∪ C) :=
  ⟨disjoint_union_left.mpr ⟨g.disj.mono_right sdiff_subset,sdiff_disjoint.symm⟩,
    by rw [union_assoc,union_sdiff_of_subset (g.word_sub i)]⟩

lemma lag : T.kit.Before (A ∪ b.word i) m.word := by

  have k := g.total.marked.before
  refine k.mono ?_ Subset.rfl
  have d := (g.cat i).disj.mono_right (g.right i).marked.subset
  exact fun _ s => mem_sdiff.mpr ⟨(g.cat i).left s,disjoint_left.mp d s⟩

omit g in
lemma lp (p : A.Plain) : (A ∪ b.word i).Plain := p.union (Marker.plain _)

omit g in
lemma spread {A B : Tokens} (d : Disjoint A B) :
    (A ∪ B).pay.width = A.pay.width + B.pay.width := by
  ext; rw [Pi.add_apply,Tokens.pay_width,Tokens.pay_width,Tokens.pay_width,sum_union d]

lemma same (p : A.Plain) (k : Fin b.n) :
    (T.base (A ∪ b.word i)).width = (T.base (A ∪ b.word k)).width := by
  rw [(lp _ p).base,(lp _ p).base,spread,spread]
  · ext ⟨s,t⟩
    rw [Pi.add_apply,Pi.add_apply,Bank.word,Bank.word,Marker.pay_width,Marker.pay_width]
    rfl
  all_goals exact (g.disj.mono_right (g.word_sub _))

lemma first_pay (p : A.Plain) {s} (ms : s ∈ F.slots) :
    ∃ x, (T.shelf F).First s (T.base (A ∪ b.word i)) x ∧
      ∀ k, i ≠ k → x ∉ T.base (A ∪ b.word k) := by
  have l := g.left i
  rw [←l.slots] at ms
  rw [(lp _ p).base]
  refine ⟨_, ⟨(l.marked.pay ms).1,rfl,(l.marked.pay ms).2⟩, ?_⟩
  intro k ne
  rw [(lp _ p).base]
  exact disjoint_left.mp (Tokens.pay_disjoint (disjoint_union_right.mpr
    ⟨g.disj.symm.mono_left (g.word_sub i), b.disjoint ne⟩)) (Marker.badge_mem ms)

end Fixture


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
