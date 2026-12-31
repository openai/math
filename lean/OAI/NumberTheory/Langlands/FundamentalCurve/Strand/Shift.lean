module
public import OAI.NumberTheory.Langlands.PointQuotient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Wind
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedSeq

/-! Level inclusions commute with realization; also after compatible translation. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}


variable {M : T.Level} [ResolutionAPI false] [BasedUniqueAPI]

lemma unique_from_horiz {S : Arith} {G : TFun B.R.N S.B}
    (m n : BasedTMap (L.horiz false).F G)
    (h : ∀ {X} (p : L.D.sub.sys.pred X),
      m.cut ((L.horiz false).cut p) = n.cut ((L.horiz false).cut p)) :
    Nonempty (TMap.Iso m.toTMap n.toTMap) := by
  obtain ⟨i,_⟩ := BasedUniqueAPI.tensor m n (.refl _) (horiz_valid L).generates
    (by simp) (by simp) (by
      intro X p
      obtain ⟨p,rfl⟩ := (horiz_valid L).full p
      simp [h])
  exact ⟨i⟩

variable {i : BasedMap (L.horiz false).F (M.horiz false).F}
    (a : L.D.sub.IsInclusion M.D.sub i)
include a

lemma commutes :
    Nonempty (TMap.Iso (i.seq (realizer M)).toTMap (realizer L).toTMap) := by
  refine unique_from_horiz (i.seq (realizer M)).toBasedTMap (realizer L).toBasedTMap ?_
  intro X p
  erw [BasedAddMap.seq_cut, a.cut, (horiz_valid M).realize_cut, (horiz_valid L).realize_cut]
  rfl

omit a [BasedUniqueAPI] in
lemma gust_cut [Wind L] (z : L.Z) {X} (p : L.D.sub.sys.pred X) :
    ((gust z).seq (realizer L).toBasedTMap).cut ((L.horiz false).cut p)
      = L.D.eval z (L.D.sub.incl p) := by
  erw [BasedAddMap.seq_cut, (Wind.law (L := L)).lifts z, (horiz_valid L).realize_cut]
  exact (L.D.eval_incl z p).symm

lemma horiz_triangle {S : Arith} {G : TFun B.R.N S.B}
    (m : BasedTMap (M.horiz false).F G)
    (n : BasedTMap (L.horiz false).F G)
    (h : ∀ {Y} (p : L.D.sub.sys.pred Y),
      m.cut ((M.horiz false).cut (WireSys.Sub.inclusion a.le p))
      = n.cut ((L.horiz false).cut p)) (X) :
    Nonempty (IsoA (m.c (i.c X)) (n.c X)) := by
  obtain ⟨j⟩ := unique_from_horiz (i.toBasedTMap.seq m) n (by
    intro Y p
    erw [BasedAddMap.seq_cut, a.cut]
    exact h p)
  exact ⟨j.c.app X⟩

lemma gust_commutes [B.Valid] [T.Valid] [TowerCompletionAPI] [Wind L] [Wind M]
    (h : L ≤ M) (z : M.Z) (X : L.H.C) :
    Nonempty (IsoA ((realizer M).c ((gust z).c (i.c X)))
      ((realizer L).c ((gust (TimeGroup.map (Tower.Level.projOfLE h) z)).c X))) := by
  exact horiz_triangle a
    ((gust z).seq (realizer M).toBasedTMap)
    ((gust (TimeGroup.map (Tower.Level.projOfLE h) z)).seq (realizer L).toBasedTMap)
    (by
      intro Y p
      rw [gust_cut, gust_cut]
      exact (Tower.Level.quotient_of_le h).eval z (L.D.sub.incl_mem p)) X
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
