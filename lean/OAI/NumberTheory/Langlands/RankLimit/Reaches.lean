module

public import OAI.NumberTheory.Langlands.RankLimit.Record
public import OAI.NumberTheory.Langlands.RankLimit.TrialLimit
import OAI.NumberTheory.Langlands.RankLimit.Recorded
import OAI.NumberTheory.Langlands.PairInd

/-!
# Upper-capped convergence to a bounded score
-/

open Filter Topology

namespace OAI.NumberTheory.Langlands.RankLimit

variable {I : Type*} {U : UFrame I} {L : I → Type*} {c : I → ℝ} {M : Type*}
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [CompleteLattice M] [Ranked M] [∀ i, CutOK (L i)] [CutOK M]

/-- The convergence of signals used for the variational comparison. -/
public structure Reaches (R : RankLimit U L c M) (f : ∀ i, Score (L i))
    (F : Score M) : Prop where
  bounded : F.Bounded
  stages : ∀ᶠ i in U.f, (f i).L2
  hasScore : R.HasScore f F
  caps (a) : R.Records (fun i => f i ⊓ .constant a) (F ⊓ .constant a)

variable {R : RankLimit U L c M} {f : ∀ i, Score (L i)} {F : Score M}

public theorem Reaches.cap (h : R.Reaches f F) {a} (ha : F ≤ .constant a) :
    R.Records (fun i => f i ⊓ .constant a) F := by
  simpa only [inf_eq_left.mpr ha] using h.caps a

public theorem Reaches.capsTrace (h : R.Reaches f F) : R.CapsTrace f F :=
  fun x a => (h.caps a).pair (R.records_ind x)

public theorem Reaches.revenue (h : R.Reaches f F) :
    R.Revenue (fun i u => (f i).pair (.ind u)) (fun u => F.pair (.ind u)) := by
  intro x y hxy
  obtain ⟨_,a,_,ha⟩ := h.bounded
  have k := h.cap ha
  refine ⟨_, (k.pair (R.records_ind y)).sub (k.pair (R.records_ind x)), ?_⟩
  filter_upwards [hxy, h.stages, k.stages, R.nonneg] with i hxy hf hk hc
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← Score.mean_slice hk.l1 hxy, ← Score.mean_slice hf.l1 hxy]
  exact Score.mean_monotone (hk.l1.slice hxy) (hf.l1.slice hxy)
    (fun t => RankIcc.cut_mono _ ((inf_le_left : _ ⊓ Score.constant a ≤ f i) t))

public theorem reaches_of_high (hb : F.Bounded) (hst : ∀ᶠ i in U.f, (f i).L2)
    (hs : R.HasScore f F)
    (h : ∀ a : ℝ, ∃ b ≥ a, R.Records (fun i => f i ⊓ .constant b) F) :
    R.Reaches f F := by
  refine ⟨hb, hst, hs, fun a => ?_⟩
  obtain ⟨b,hb,h⟩ := h a
  refine (h.inf (R.records_constant a)).congr (.of_forall fun i => ?_)
  rw [inf_assoc, inf_eq_right.mpr (Score.constant_mono (L := L i) hb)]

end OAI.NumberTheory.Langlands.RankLimit
