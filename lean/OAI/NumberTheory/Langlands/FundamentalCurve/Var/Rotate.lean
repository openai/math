module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Domain

/-!
# Changing a word by reindexing
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]
variable {H' : Type} [CompleteLattice H'] [Ranked H'] [CutOK H']

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
variable (v : V.Resident)
include v

omit [GrowthTheorem] in
lemma Voice.Resident.tax_iso (hx : D.Legal m X) (ht : D.Formula T)
    (f : IsoA E G) (hr : 0 ≤ r) (z) :
    V.tax X z r r (Rule.push f.hom T) = V.tax X z r r T := by
  obtain ⟨n,i,a,t⟩ := v.toRegulated.teller hx z
  apply mul_right_cancel₀ (D.jewel.positive t.atX.green).ne'
  rw [← t.fee _ _ ht, ← t.fee _ _ (ht.push f.hom)]
  refine (a.push (ht.le ..) hr hr f.hom).antisymm ?_
  have h := a.push ((ht.push f.hom).le n i) hr hr f.inv
  erw [← Mor.seq_push,← wl_seq] at h
  simpa [Rule.push] using h

namespace Parlor

omit v [SurfaceTheorem] [PriceTheorem] [GrowthTheorem] in
variable (P) in
structure Turns (Q : Parlor g V κ G H') (e : ι ≃ κ) (f : IsoA E G)
    (turn : L → H') [MetricSpace L] [MetricSpace H'] : Prop where
  cont : Continuous turn
  view {m : Machine D.P} (B : Book g ι m) {T} : D.Formula T →
    Q.view (B.reindex e.toEmbedding) (Rule.push f.hom T) = turn (P.view B T)

variable [MetricSpace L] [RankMetric L] [MetricSpace H'] [RankMetric H']
variable {Q : Parlor g V κ G H'} {turn : L → H'} {e : ι ≃ κ} {f : IsoA E G}

omit [GrowthTheorem] in
lemma Turns.main (s : P.Turns Q e f turn) (h : P.Seen α) (z) :
    Q.main z (turn α) = P.main (z ∘ e) α := by
  refine tendsto_nhds_unique_of_eventuallyEq (toll.limit _ _) (toll.limit _ _)
    (.of_forall fun r => ?_)
  suffices toll (Q.main z) r r (turn α) = toll (P.main (z ∘ e)) r r α by
    dsimp only; rw [this]
  refine closure_minimal ?_ (isClosed_eq ((continuous_toll _ r.2 r.2).comp s.cont)
    (continuous_toll _ r.2 r.2)) h
  rintro _ ⟨_,B,T,ht,rfl⟩
  change toll _ _ _ (turn _) = _
  rw [← s.view B ht,← (Q.hires _).tax _ (ht.push f.hom), ← (P.hires _).tax _ ht,
    Book.X_reindex, Book.link_reindex, v.tax_iso B.legal ht _ r.2]; rfl

omit [GrowthTheorem] in
lemma Turns.clear (s : P.Turns Q e f turn) (h : P.Clear α) : Q.Clear (turn α) := by
  refine ⟨?_, fun z => (s.main v h.seen z) ▸ h.finite _⟩
  refine closure_minimal ?_ (isClosed_closure.preimage s.cont) h.seen
  rintro _ ⟨_,B,T,ht,rfl⟩
  exact Plain.seen ⟨_,_,_,ht.push f.hom, s.view B ht⟩

lemma Turns.form (s : P.Turns Q e f turn) (h : P.Clear α) :
    Q.form (turn α) = (P.form α).submatrix e.symm e.symm := by
  refine (s.clear v h).eq v ((h.herm v).submatrix _) (fun z => ?_)
  rw [s.main v h.seen, h.square v, glow, M.square_comp, ← M.eval_reindex _ _ e.symm]
  simp

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
