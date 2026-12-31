module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointFull

/-!
# Weaker form of unary settlement

Same continuous payment, same jets, but no strong delivery requirement.
For use at stations other than those covered by the terrain unary service.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open MeasureTheory Set
open scoped Ac

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}

variable {c : Capsule C sites} (L : Lease c) {U : UFrame I} (hc : c.Valid U)
variable [Serre.Available.{0}]

structure Cleared (a : ℝ) : Prop where
  continuous : ContinuousOn L.r (Set.Ico 0 a)
  mono : MonotoneOn L.r (Set.Ico 0 a)
  paid (v : Viewport U) (hv : v.Macro) {d : ℝ} (hd : 0 < d) {j : ℝ} (hj : j ∈ Set.Ioo 0 a) :
    L.Paid hc v d j
  witness {j : ℝ} (hj : j ∈ Set.Ioo 0 a) :
    ∃ K, L.job.JetCert U j K

variable {L hc} {a j : ℝ}

lemma Settled.cleared (s : L.Settled hc a) : L.Cleared hc a where
  continuous := s.continuous
  mono := s.mono
  paid := s.paid
  witness hj := (s.witness hj).imp (fun _ h => h.1)

lemma Cleared.full [U.CI] (s : L.Cleared hc a) (hj : j ∈ Ioo 0 a) :
    L.job.Full U j :=
  Lease.full s.continuous s.mono (fun v hv _ => s.paid v hv one_pos) hj

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
