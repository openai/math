module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Loan
import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Gentle

/-!
# Vacancy frames

Unilateral bump data for positively priced plain Year words,
designed to depend only on a station (so available on a deck,
before year economic apparatus).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pad

open PIT Supply Bursary Filter
open scoped Topology

variable {I : Type}

/-- A positive Width era test, allowing convergence even from below. -/
structure Broad (s : Station I) (x : Qty) (A : I → Tokens) (n : I → Marker) : Prop
    extends Gentle s x n A where
  plain : ∀ᶠ i in s.U.f, (A i).Plain

/-- The same test, and a fresh increment bringing it to the strict side
of the threshold. Positive but shrinking width on the increment itself. -/
structure Frame (s : Station I) (x : Qty) (A D : I → Tokens) (n : I → Marker) : Prop
    extends Broad s x A n where
  strict : OrdMark s x (fun i => A i ∪ D i) n
  tender : Tender s D
  fits : Fits s A n D
  paid : ∀ᶠ i in s.U.f, (D i).Plain ∧ s.F.White (D i).width

/-- To keep bump choices across pledges sharing a deck. -/
structure Sync (s t : Station I) : Prop where
  u : s.U = t.U
  face : s.F = t.F
  pad : s.pad = t.pad
  trim : s.trim = t.trim
  batch : s.batch = t.batch
  kit : s.K =ᶠ[s.U.f] t.K

namespace Sync

variable {s t : Station I} (e : Sync s t) {x : Qty}
variable {A D : I → Tokens} {n : I → Marker}

include e

lemma symm : Sync t s where
  u := e.u.symm
  face := e.face.symm
  pad := e.pad.symm
  trim := e.trim.symm
  batch := e.batch.symm
  kit := by rw [← e.u]; exact e.kit.symm

lemma allowed (a : Allowed s.U s.K s.F A) : Allowed t.U t.K t.F A := by
  rw [← e.u, ← e.face]
  refine ⟨?_, a.fits⟩
  filter_upwards [e.kit, a.valid] with i eq g
  rwa [← eq]

lemma gate (a : ∀ᶠ i in s.U.f, s.Gate (n i)) : ∀ᶠ i in t.U.f, t.Gate (n i) := by
  simp only [← e.u, Station.Gate, ← e.face, ← e.batch]
  exact a

lemma marked (a : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (n i) ∧ (n i).slots = s.F.slots) :
    ∀ᶠ i in t.U.f, (t.K i).Marked (A i) (n i) ∧ (n i).slots = t.F.slots := by
  rw [← e.u, ← e.face]
  filter_upwards [e.kit, a] with i eq g
  rwa [← eq]

lemma ordMark (a : OrdMark s x A n) : OrdMark t x A n where
  white := by rw [← e.face]; exact a.white
  width := by
    cases a.width
    constructor <;> simp only [← e.face, ← e.pad, ← e.u] <;> assumption
  allowed := e.allowed a.allowed
  marked := e.marked a.marked
  gate := e.gate a.gate
  trim := by rw [← e.trim]; exact a.trim
  plain := by rw [← e.u]; exact a.plain

lemma broad (a : Broad s x A n) : Broad t x A n where
  white := by rw [← e.face]; exact a.white
  current := by rw [← e.face, ← e.u]; exact a.current
  nonneg := by rw [← e.u]; exact a.nonneg
  tendsto := by rw [← e.u]; exact a.tendsto
  allowed := e.allowed a.allowed
  marked := e.marked a.marked
  gate := e.gate a.gate
  spare := by rw [← e.u]; exact a.spare
  plain := by rw [← e.u]; exact a.plain

lemma frame (a : Frame s x A D n) : Frame t x A D n where
  toBroad := e.broad a.toBroad
  strict := e.ordMark a.strict
  tender := by
    refine ⟨e.allowed a.tender.allowed, ?_, ?_⟩
    · rw [← e.u]; exact a.tender.spare
    · rw [← e.u, ← e.face]; exact a.tender.width
  fits := by
    constructor
    · rw [← e.u]; exact a.fits.disj
    · rw [← e.u]
      filter_upwards [e.kit, a.fits.before] with i eq g
      rwa [← eq]
  paid := by rw [← e.u, ← e.face]; exact a.paid

end Sync

theorem Broad.frame [LoanBank] {s : Station I} {x : Qty} {A : I → Tokens} {n : I → Marker}
    (a : Broad s x A n) (hs : s.Adjusted) :
    ∃ D, Frame s x A D n := by
  obtain ⟨D, p⟩ := LoanBank.advance hs a.spare a.toGentle.need_tendsto
  refine ⟨D, a, p.ordinary hs a.toGentle a.plain, p.toTender, p.fits a.toGentle, ?_⟩
  filter_upwards [p.steps, p.white] with i step pos using ⟨step.1, pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pad
