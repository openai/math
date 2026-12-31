module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease

/-!
# Triumph at a single yaw

Together these yield settlement.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {sites : I → Type}
  [Serre.Available.{0}]

structure Triumph {c : Capsule C sites} (L : Lease c)
    {U : UFrame I} (hc : c.Valid U) (u : ℝ) : Prop where
  witness : ∃ K, L.job.JetCert U u K ∧ L.job.Strong U u K
  paid (v : Viewport U) (hv : v.Macro) {d : ℝ} (hd : 0 < d) : L.Paid hc v d u

lemma settled_of_triumph {c : Capsule C sites} {L : Lease c}
    {U : UFrame I} {hc : c.Valid U} {a}
    (co : ContinuousOn L.r (Set.Ico 0 a))
    (m : MonotoneOn L.r (Set.Ico 0 a))
    (h : ∀ u ∈ Set.Ioo 0 a, L.Triumph hc u) :
    L.Settled hc a :=
  ⟨co, m, fun _ hv _ hd _ hj => (h _ hj).paid _ hv hd,
    fun hj => (h _ hj).witness⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Lease
