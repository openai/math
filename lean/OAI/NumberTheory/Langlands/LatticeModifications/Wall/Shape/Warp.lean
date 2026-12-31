module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VLoom

/-!
Raising stages: compatibility of ECy transport.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} {S : Shape R} {m l m' l' : ℕ}
variable {h : S.Fits m l} {h' : S.Fits m' l'} {hm : (m:ℕ∞) ≤ m'} {hl : (l:ℕ∞) ≤ l'}
variable {X Y X' Y' : Space R.k}
variable {f : X ⟶ S.trim m} {f' : X' ⟶ S.trim m'}
    {p : Y ⟶ S.atlas l} {p' : Y' ⟶ S.atlas l'}
    {u : Y ⟶ X} {u' : Y' ⟶ X'} {i : X' ⟶ X} {j : Y' ⟶ Y}

variable (s : IsPullback p u (S.bridge h) f)
    (t : IsPullback f' i (S.lowerTrim hm) f)
    (s' : IsPullback p' u' (S.bridge h') f')
    (t' : IsPullback p' j (S.forget hl) p) (e : j ≫ u = u' ≫ i)

include s t s' in
lemma warp_fourth (hl : (l:ℕ∞) ≤ l') :
    ∃ j : Y' ⟶ Y, IsPullback p' j (S.forget hl) p ∧ j ≫ u = u' ≫ i := by
  have w := s'.paste_vert t
  rw [cross_bridge h h' hm hl] at w
  obtain ⟨j,a,b⟩ := s.exists_lift (p' ≫ S.forget hl) _ ((Category.assoc ..).trans w.w)
  rw [← b] at w
  exact ⟨j,w.of_bot a.symm s,b⟩

include s in
lemma warp_frame (h' : S.Fits m' l') (hm : (m:ℕ∞) ≤ m') (hl : (l:ℕ∞) ≤ l') :
    ∃ (X' Y' : Space R.k) (f' : X' ⟶ _) (p' : Y' ⟶ _) (i : X' ⟶ X) (u' : Y' ⟶ X') (j : Y' ⟶ Y),
      IsPullback f' i (S.lowerTrim hm) f ∧ IsPullback p' u' (S.bridge h') f' ∧
      IsPullback p' j (S.forget hl) p ∧ j ≫ u = u' ≫ i := by
  have t := pb.isPullback (S.lowerTrim hm) f
  have s' := pb.isPullback (S.bridge h') (pb.fst (S.lowerTrim hm) f)
  obtain ⟨j,r⟩ := warp_fourth s t s' hl
  exact ⟨_,_,_,_,_,_,j,t,s',r⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]

variable [NeZero l] [NeZero l'] [S.River] [S.Hall]
    [ChartDimAPI R.k] [ECyAPI R.k] [AngleLaw R] [TrimOrientLaws R]

include e
lemma warp {a b a' b' : ℤ} (cx : PerfectQP X) (dx : DimLE X a)
    (d : a - b = R.jetDimens m - S.overhead l)
    (d' : a' - b' = R.jetDimens m' - S.overhead l')
    (g : a - a' = (R.jetDimens m : ℤ) - R.jetDimens m') (z : ECy X a) :
    DimLE X' a' ∧
    ECy.cap ((S.forgetOp hl).base t') b' (ECy.cap ((S.bridgeOp h).base s) b z) =
      ECy.cap ((S.bridgeOp h').base s') b' (ECy.cap ((S.lowerTrimOrient hm).base t) a' z) := by
  have rep := (hall_PQP _).rep (hall_PQP _).charted (S.lowerTrim hm)
  have cx' := (rep t cx).charted
  have c := River.bridge h
  have c' : Course (S.bridgeOp h') (b'-a') := by
    convert River.bridge h' using 1
    omega
  have k : Course (S.forgetOp hl) (b'-b) := by
    convert River.forget hl (S:=S) using 1
    omega
  have cy := c.stays s cx.charted
  have dy : DimLE Y b := ((c.base s).dim cx.charted (by omega)).2 dx
  have dx' := (c'.dim_aboard s' cx').1 ((k.dim_aboard t' cy).2 dy)
  refine ⟨dx',?_⟩
  have st := t'.paste_vert s
  have lm := S.strong_lowerTrimOrient hm
  rw [← loom s t' rfl rfl st c.rep (S.sound_bridge h).rep
    (d.symm ▸ S.bridgeOp_degree h) (S.sound_forget hl).rep k cx.charted cy dy z,
    ← loom t s' e.symm (cross_bridge h h' hm hl) st rep lm.rep
      (g.symm ▸ lm.degree) (S.sound_bridge h').rep c' cx.charted cx' dx' z,
    S.bridgeOp_cross h h' hm hl _ rfl]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
