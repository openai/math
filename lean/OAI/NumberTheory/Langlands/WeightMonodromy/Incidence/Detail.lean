module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Board
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed.Patch
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale.Fit

/-!
# More detail

Refine any pair of coarse meshes, obtaining the cuts needed for the full
strength of incidence. We spend a little extra in cardinality, still
within Neat. The conclusion is phrased with a Board so that underlying
side equalities hold definitionally.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Finset

variable {L V ι κ : Type}

namespace Scale

/-- A neat mesh with fine resolution. -/
structure Detail (s : Scale) (Q : Meshed L ι) : Prop extends neat : Q.Neat s.R where
  resolution : Q.Fine s.η

variable {s : Scale} (h : s.Valid)
include h

lemma Valid.η_sixteenth : s.η ≤ 1/16 := h.η_le.trans (h.τ_tiny.trans (by norm_num))

lemma Valid.detail' {Q : Meshed L ι} (m : Q.Quality (10 * s.R) s.η) (g : Q.toSide.Good)
    (lo : -s.R ≤ Q.I.lo) (hi : Q.I.hi ≤ s.R) :
    s.Detail Q where
  good := m.good g
  lo := lo
  hi := hi
  fine := m.fine.mono h.η_sixteenth
  count := by
    rw [show 1000 * s.R = 100 * (10 * s.R) by ring]
    exact m.count
  resolution := m.fine

lemma Valid.detail {Q : Meshed L ι} (m : Q.Quality s.R s.η) (g : Q.toSide.Good)
    (lo : -s.R ≤ Q.I.lo) (hi : Q.I.hi ≤ s.R) :
    s.Detail Q :=
  h.detail' (m.mono (by linarith only [h.one]) le_rfl) g lo hi

end Scale

variable [Fintype ι] [Fintype κ] [Fintype V]
variable {P : Route V L} {Q : Meshed L ι} {U : Meshed L κ}

namespace Meshed

def marks (Q : Meshed L ι) : Finset ℝ := Q.I.endpoints ∪ Q.ends

lemma count_marks {R : ℝ} (hr : 0 ≤ R) (hc : (Nat.card ι : ℝ) ≤ exp R) :
    Count Q.marks (R + 1 + 1) := by
  have h : Count (univ : Finset ι) R := by
    rwa [Count, card_univ, ← Nat.card_eq_fintype_card]
  exact (Count.endpoints _).union (h.biUnion (fun _ _ => Count.endpoints _))
    (by linarith only [hr]) le_rfl

end Meshed

namespace Route.Ranged

variable (p : P.Ranged)
include p

private lemma mark_high (hc : (Nat.card ι : ℝ) ≤ exp (100 * P.R))
    {Y : Side L} (g : Y.Good) (lo : -P.R ≤ Y.I.lo) (hi : Y.I.hi ≤ P.R)
    {t} (ht : Count t (100 * P.R + 1 + 1)) :
    let B : Board := ⟨P.R, Q.marks ∪ t⟩
    B.Controlled (200 * P.R) ∧ P.Detail (B.high Y) ∧ P.BackCut Q (B.high Y) := by
  intro B
  have c : B.Controlled (200 * P.R) := by
    refine ⟨p.one, ?_, (Meshed.count_marks (by linarith only [p.one]) hc).union ht ?_ ?_⟩
    · change 10 * P.R ≤ _
      linarith only [p.one]
    · linarith only [p.one]
    · linarith only [p.one]
  have clear {v} (hv : v ∈ P.active) {x} (hx : x ∈ Q.marks) :
      (B.high Y).Clear (x - P.logP v) :=
    B.high_clear_back p.mem_logs B.zero_coarse hv (B.marks_coarse (mem_union_left _ hx))
  exact ⟨c, p.detail' (c.high (by linarith) lo hi) g lo hi,
    fun _ hv _ hx => clear hv (mem_union_left _ hx),
    fun _ hv i _ hx => clear hv (mem_union_right _ (Q.endpoints_subset_ends i hx))⟩

/-- A high mesh respecting an old low one. -/
lemma high_board (hc : (Nat.card ι : ℝ) ≤ exp (100 * P.R))
    {Y : Side L} (g : Y.Good) (lo : -P.R ≤ Y.I.lo) (hi : Y.I.hi ≤ P.R) (Q : Meshed L ι) :
    ∃ B : Board, P.Detail (B.high Y) ∧ P.BackCut Q (B.high Y) :=
  ⟨_, (mark_high (Q := Q) p hc g lo hi Count.empty).2⟩

/-- Refine two meshes. -/
lemma upgrade (low : P.Low Q.toSide) (high : P.High U.toSide)
    (q : Q.Quality P.R (1 / 16)) (u : U.Quality P.R (1 / 16)) :
    ∃ B : Board,
      P.Detail (B.low Q.toSide) ∧ P.Detail (B.high U.toSide) ∧
      P.LowCut (B.low Q.toSide) (B.high U.toSide) ∧
      P.HighCut Q.toSide (B.high U.toSide) ∧
      (∃ f, (B.low Q.toSide).Refines Q f) ∧ (∃ f, (B.high U.toSide).Refines U f) := by
  let B : Board := ⟨P.R, Q.marks ∪ U.marks⟩
  obtain ⟨c, h, b⟩ := mark_high (Q := Q) p q.count high.toGood high.lo high.hi
    (Meshed.count_marks (Q := U) (by linarith only [p.one]) u.count)
  have l : P.Detail (B.low Q.toSide) := p.detail' (c.low (by linarith) low.lo low.hi)
    low.toGood low.lo low.hi
  have q' : Q.marks ⊆ B.coarseCuts := fun _ hx => B.marks_coarse (mem_union_left _ hx)
  have u' : U.marks ⊆ B.coarseCuts := fun _ hx => B.marks_coarse (mem_union_right _ hx)
  refine ⟨B, l, h, B.cut_low p.mem_logs (fun _ hx => u' (mem_union_left _ hx)), b.high,
    l.good.refines_of_clear (q.good low.toGood) rfl (fun _ hx => ?_),
    h.good.refines_of_clear (u.good high.toGood) rfl (fun _ hx => ?_)⟩
  · exact B.low_clear (B.coarse_low (q' (mem_union_right _ hx)))
  · exact B.high_clear (B.coarse_high (u' (mem_union_right _ hx)))

end Route.Ranged
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
