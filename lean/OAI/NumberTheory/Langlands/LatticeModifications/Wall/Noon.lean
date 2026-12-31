module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Daybook
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AnyMoment

/-!
# The actual locus of a partial marking already fixes retained markings exactly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space Rain MulOpposite Filter _root_.Topology Set

set_option autoImplicit false

variable {R : Roster} {S : Shape R} {D : Setting R}
variable {c : Clasp S} {O : Screen D S}

namespace Clasp.Bow

/-- Actual-label version of Bow.shines. -/
lemma now [Gutters R] (h : c.Bow) (diag : OpenImm (Space.diagonal O.spBase))
    {e : (O.level : ℕ∞) ≤ c.l} {P : Prism R.k} {y : c.markedSpace O e P.R}
    {i} (r : c.rel P i y.1.2) {d} (m : point y P.star ∈ c.actualLocus O e d) :
    ∃ j ∈ c.U, O.reading.pick i (op j • D.plaques.diagram d) = y.1.1 := by
  let tip : Scan.Filtertip c.f c.U := {
    ok := c.rel
    map p φ := h.map p φ
    ratio a b := h.ratio a b
    cover x w r := by
      obtain ⟨B,u,φ,q,i,hi,k⟩ := h.cover x w r
      exact ⟨B,u,φ,q,i,hi,k.rel⟩
  }
  obtain ⟨Q,w,j,s,eq⟩ := m
  obtain ⟨T,φ,g,e'⟩ := Q.common P w y eq
  have ew : c.Z.map φ w.1.2 = c.Z.map g y.1.2 := congrArg (fun v => v.1.2) e'
  have eo : O.sp.map φ w.1.1 = O.sp.map g y.1.1 := congrArg (fun v => v.1.1) e'
  have r₁ := ew ▸ h.map s.rel φ
  have r₂ := h.map r g
  obtain ⟨k,m,f⟩ := O.reading.scan.orbit_filtertip diag tip e
    T _ _ _ (h.low r₁) (h.low r₂) r₁ r₂
  refine ⟨_,m, Clear.reflects_beam diag g ?_ ?_⟩
  · exact (O.reading.base i _).trans ((S.forget_forget i.x le_top e).symm.trans
      ((congrArg _ (h.low r)).trans y.2.symm))
  · rw [O.reading.map,← eo,← s.pick,O.reading.map]
    exact (f _).symm

end Clasp.Bow

lemma Eon.Valid.anyMoment [Gutters R] (diag : OpenImm (Space.diagonal O.spBase))
    {B : Set R.I} {q : Eon} {a} (h : q.Valid (S.arrow B) a)
    (bow : h.brooch.Bow) (turns : h.brooch.Turns)
    {α : Type} {k : D.Stone → α}
    (stable : ∀ j ∈ R.keystone q.t, ∀ x, k (op j • x) = k x)
    (p : h.brooch.ReadingPattern O k (R.aim B).ker)
    (e : (O.level : ℕ∞) ≤ q.l) :
    h.brooch.AnyMoment O e B := by
  intro P y i r d
  constructor
  · intro m
    obtain ⟨j,hj,x⟩ := bow.now diag r m
    obtain ⟨_,m',e⟩ := h.read_unmarked stable p r hj (D.plaques.diagram d)
    exact ⟨_,m',by rw [O.reading.shift,e,x]⟩
  · rintro ⟨j,hj,x⟩
    have rel := turns _ _ _ r j (h.ker_le_brooch hj)
    exact ⟨_,_,_,⟨bow.low rel,rel,x⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
