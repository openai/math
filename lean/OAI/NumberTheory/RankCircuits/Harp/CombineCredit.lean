/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Hear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {I A B : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {X : z.Z.Pt}
  {a : QPack z.E I A}
  {d : QPack z.E I B}
variable {w : ℝˢ} {D : topS.R} {k : Counts B}

variable {C : NSA.Obj.{0}} {e : QPack z.E I C} {l : Counts C} {D' : topS.R}

omit [z.Ukulele] in
lemma lines_union (P : Pool z.E I) (d : QPack z.E I B) (e : QPack z.E I C) :
    P.lines (UnionObj.elim d e) = UnionObj.elim (P.lines d) (P.lines e) := by
  standardize; funext x; cases x <;> rfl

omit [z.Ukulele] in
private lemma pays_merge [ia : HFinite A] [ib : HFinite B] [ic : HFinite C]
    (a : Book z.E A) (d : Book z.E B) (e : Book z.E C)
    (h : Pays a (UnionObj.elim (repeatBy k d) (repeatBy l e))) :
    Pays a (repeatBy (UnionObj.elim k l) (UnionObj.elim d e)) := by
  standardize with ia ib ic h
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  exact Spectral.Sale.pays_merge h

variable {z}

theorem Credit.union (m : z.Credit g P X w d k D)
    (n : z.Credit g P X w e l D')
    (p : BeatPrice g w) :
    z.Credit g P X w (UnionObj.elim d e) (UnionObj.elim k l) (D + D') := by
  have := m.small
  have := n.small
  have : topS.Small B := m.small.mono (by trop)
  have : topS.Small C := n.small.mono (by trop)
  refine ⟨inferInstance,?_,?_,?_,?_⟩
  · intro j; rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [UnionObj.elim_left]; exact m.clear i
    · rw [UnionObj.elim_right]; exact n.clear i
  · intro j; rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [UnionObj.elim_left]; exact m.play i
    · rw [UnionObj.elim_right]; exact n.play i
  · intro j; rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
    · simpa using m.modest i
    · simpa using n.modest i
  · intro; rw [yieldSum,UnionObj.sum (by legal)]
    have h := m.quote; have k := n.quote
    simp only [yieldSum,volumes_apply,UnionObj.elim_left,UnionObj.elim_right] at h k ⊢
    rtrop only [h,k]

theorem Credit.bid_union (m : z.Credit g P X w d k D)
    (n : z.Credit g P X w e l D')
    (debit : z.Debit g P w a) (p : BeatPrice g w) (s : z.Stage g X)
    (pay : Pays (P.lines a) (P.lines (UnionObj.elim (repeatBy k d) (repeatBy l e)))) :
    z.Bid g P X w a (D+D') := by
  have := debit.small.finite
  have := m.small.finite
  have := n.small.finite
  apply (m.union n p).bid debit p s
  rw [lines_union, lines_reps, lines_reps] at pay
  rw [lines_reps, lines_union]
  exact z.pays_merge _ _ _ pay

end OAI.NumberTheory.RankCircuits.Archive
