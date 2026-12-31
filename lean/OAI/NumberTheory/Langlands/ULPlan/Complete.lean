module

public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.UFrame.Diagonal
import OAI.NumberTheory.Langlands.Length.EGap

/-! # Complete subobject lattices in a measured ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{max u v}]
variable [U.CI]

variable {P} in
theorem Transfers.eComplete {k : ∀ i, Length (C i) ℝ≥0∞} {L : Length P.cat ℝ≥0∞}
    (h : P.Transfers k L) : L.EComplete := by
  intro X s hs
  choose x hx using fun n => P.sub_surjective X (s n)
  let d : ∀ i, Sb (X.rep i) → Sb (X.rep i) → ℝ≥0∞ := fun i => (k i).sbEDist
  have hh : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ᶠ i in U.f, d i (x m i) (x n i) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => (h.sbEDist X (x m) (x n)).eventually (gt_mem_nhds ?_)⟩
    rw [hx, hx]
    exact hN m hm n hn
  obtain ⟨y, hy⟩ := U.cauchy_diagonal zero_lt_one d x hh
  refine ⟨P.sub X y, fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hδε⟩ := exists_between hε
  obtain ⟨N,hN⟩ := hy δ hδ
  refine ⟨N, fun m hm => lt_of_le_of_lt ?_ hδε⟩
  rw [← hx m]
  exact le_of_tendsto (h.sbEDist X (x m) y) ((hN m hm).mono fun _ => le_of_lt)

variable {P} in
theorem Transfers.complete {k : ∀ i, Length (C i) ℝ} {L : Length P.cat ℝ}
    (h : P.Transfers k L) : L.Complete :=
  L.en_eComplete.mp (transfers_en_iff.mpr h).eComplete

instance : ELengthComplete P.cat := ⟨P.transfers.eComplete⟩

instance [P.FiniteMass] : LengthComplete P.cat where
  complete := by
    rw [← Length.en_eComplete, en_len]
    exact P.transfers.eComplete

end OAI.NumberTheory.Langlands.ULPlan
