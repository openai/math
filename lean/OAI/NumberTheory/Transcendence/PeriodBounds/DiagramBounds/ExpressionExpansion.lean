module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.SlotRates
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.PreparedGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Stub
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.DimensionBounds


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open scoped Alphabet
open OAI.NumberTheory.Transcendence.Schanuel.Presentation Seating VolumeComparison FourierGates Filter

abbrev melodies (k η : ℝ) (n : ℕ) : Reg ℕ :=
  ModeEstimates.modes k η n Nat.succ

lemma capacity [Digit] (choir : ModeEstimates.Choir) {k : ℝ} (hk : 2 ≤ k) (η : ℝ) (n : ℕ) :
    Capacity (counter k (melodies k η) n) n where
  page _ _ _ h := choir.crew_page (le_trans (by norm_num) hk) n h
  mode := choir.crew_modes hk η n

variable [Digit]
    {V : Chapel} {I : Type} {a : Hour V I} {t : Tent V}
    {Names : Type} {r : ℕ} {p : Names → Plan a.SectorChart r}
    {K : Type} [Field K]

/-- The primitive gates. -/
abbrev notes (Q : ArithmeticGates t (tunes p))
    (φ : K →+* qbar) (k η : ℝ) (x : Names) (n : ℕ) :
    (counter k (melodies k η) n).GateEvaluation ((p x).inputsOf V.RankI) (Fleet Bool K) :=
  fun z => (Q.loopData (x,z)).fleet φ k η n Nat.succ

lemma basic_notes (Q : ArithmeticGates t (tunes p))
    (φ : K →+* qbar) (k η : ℝ) (x : Names) (n : ℕ) (z) :
    Q.Basic φ k η n _ (notes Q φ k η x n z) :=
  .title (x,z)

variable [NumberField K]
    {Q : ArithmeticGates t (tunes p)}
    {φ : K →+* qbar} {N : ℕ} {X : ℝ}
    (receipt : Q.Receipt φ N X)
    (S : Bool → ℝ)
    (invoice : Invoice V.RankI r) (k η : ℝ) (x : Names)
    {Y : Type} [Alphabet Y] [AddCommGroup Y]
    (m : SampleProduct V.RankI a.SectorChart Y)
    (probe : Probe Y) (J τ : ℝ) (n : ℕ)

/-- Pair of arithmetic expressions in standard syntax,
specialized at a field and receipt. Dependencies:
the dish is prescribed by the invoice and ready platter and plan;
even without a receipt, the joint expression
`job ℓ (notes Q φ k η x) ...` is available for any branchAt.
Only the branchAt below uses the receipt **as data**;
the gates themselves come from the songbook via `φ`.
-/
abbrev twin : Job K :=
  job (receipt.branchAt S) (notes Q φ k η x)
    (invoice.order k m (p x)) probe J τ n

lemma both_twin :
    (twin receipt S invoice k η x m probe J τ n).Both (Q.Basic φ k η n) :=
  render_all (basic_notes Q φ k η x n)

lemma reference_twin :
    (twin receipt S invoice k η x m probe J τ n).D.gates = [] :=
  render_known

lemma form_twin (choir : ModeEstimates.Choir)
    (hk : 2 ≤ k) (hs : invoice.Signed) (ready : Ready k m (p x))
    {n₀ : ℕ} (hl : large n₀ invoice.recipe J τ invoice.budget) :
    (twin receipt S invoice k η x m probe J τ n).Form k n n₀ := by
  obtain ⟨he,hw⟩ := hs k m (p x) ready
  rw [← he] at hl
  have hk' : 0 < k := lt_of_lt_of_le (by norm_num) hk
  exact render_form (m := counter k (melodies k η) n) hk' (capacity choir hk η n) hl hw

lemma shape_twin (hk : 2 ≤ k) (hs : invoice.Signed) (ready : Ready k m (p x)) :
    let j := twin receipt S invoice k η x m probe J τ n
    j.A.HasShape k (shape invoice.recipe.menu) ∧
    j.D.HasShape k (shape (invoice.recipe.refMenu J τ)) := by
  rw [← (hs k m (p x) ready).1]
  have hk' : 0 < (counter k (melodies k η) n).k := lt_of_lt_of_le (by norm_num) hk
  refine ⟨shape_render _ _ hk' _, ?_⟩
  exact shape_render _ _ hk' _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
