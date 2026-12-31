module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Hinge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stock
public import OAI.NumberTheory.Langlands.RankedLimit

/-!
Visible cuts, pressure agreement
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d s : Machine D.P} {E F G : N}
variable {ι : Type} [Fintype ι] {g : Gallery D} {V : Voice D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  {P : Parlor g V ι E L}

namespace Parlor
variable (P)

def Plain (u : L) := ∃ m, ∃ b : Book g ι m, ∃ T, D.Formula T ∧ P.view b T = u

lemma plain (b : Book g ι m) {T} (ht : D.Formula T) : P.Plain (P.view b T) := ⟨_,b,T,ht,rfl⟩

lemma plain_top : P.Plain ⊤ := ⟨_, .empty _ _, _, .full D.scene .., P.full _⟩

lemma plain_bot : P.Plain ⊥ := ⟨_, .empty _ _, ⊥, .bot, P.bot _⟩

variable {P}

lemma Plain.above {u : L} (h : P.Plain u) (b : Book g ι m) :
    ∃ n, ∃ a : Book g ι n, ∃ i, b.Into a i ∧ ∃ T, D.Formula T ∧ P.view a T = u := by
  obtain ⟨_, c, T, ht, rfl⟩ := h
  obtain ⟨_, a, ⟨i,hi⟩, j, hj⟩ := b.joint c
  exact ⟨_,a,i,hi,_,ht.extend j, P.extend hj _⟩

lemma Plain.both {u v : L} (h : P.Plain u) (k : P.Plain v) :
    P.Plain (u ⊓ v) ∧ P.Plain (u ⊔ v) := by
  obtain ⟨_, b, T, ht, rfl⟩ := h
  obtain ⟨_, a, i, hi, U, hu, rfl⟩ := k.above b
  rw [← P.extend hi, ← P.inf, ← P.sup a (ht.extend i) hu]
  exact ⟨P.plain _ ((ht.extend i).inf hu), P.plain _ ((ht.extend i).sup hu)⟩

lemma bill {J : CutTilt L} (h : J.Uses P.Plain) :
    ∃ m, ∃ b : Book g ι m, ∃ K : CutTilt (Rule m E), K.Uses D.Formula ∧ K.refMap (P.view b) = J := by
  induction J with
  | nil => exact ⟨_, .empty _ _, [], by simp, rfl⟩
  | cons p J ih =>
    obtain ⟨r,u⟩ := p
    obtain ⟨hu,hJ⟩ := (CutTilt.uses_cons ..).mp h
    obtain ⟨_, b, K, hK, rfl⟩ := ih hJ
    obtain ⟨_, a, i, hi, U, hU, e⟩ := hu.above b
    refine ⟨_,a,(r,U) :: K.refMap (fun T => T.extend i), ?_, ?_⟩
    · rw [CutTilt.uses_cons, CutTilt.uses_refMap]
      exact ⟨hU, hK.mono (fun _ ht => ht.extend i)⟩
    · rw [CutTilt.refMap_cons, e, ← CutTilt.refMap_comp]
      simp only [Function.comp_def, P.extend hi]

variable [MetricSpace L] [RankMetric L]

abbrev Seen (P : Parlor g V ι E L) (u : L) :=
  u ∈ closure {u | P.Plain u}

omit [RankMetric L] in
lemma Plain.seen {u} (h : P.Plain u) : P.Seen u := subset_closure h

lemma Seen.inf {u v} (h : P.Seen u) (k : P.Seen v) : P.Seen (u ⊓ v) :=
  map_mem_closure₂ lipschitz_rk_inf.continuous h k (fun _ a _ b => (Plain.both a b).1)

lemma Seen.sup {u v} (h : P.Seen u) (k : P.Seen v) : P.Seen (u ⊔ v) :=
  map_mem_closure₂ lipschitz_rk_sup.continuous h k (fun _ a _ b => (Plain.both a b).2)

namespace Hire
variable {φ ψ : Degree L} {x : M.Probe ι}
variable (p : P.Hire x φ) (q : P.Hire x ψ)
include p q

lemma agree (t : ℝ) {J : CutTilt L} (h : J.Uses P.Seen) : hm φ t J = hm ψ t J := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨K,k,hk⟩ := CutTilt.exists_near_uses J {u | P.Plain u} h (half_pos he)
  obtain ⟨_, b, T, ht, rfl⟩ := bill hk
  refine (abs_sub_le _ (hm φ t (T.refMap (P.view b))) _).trans ?_
  have hp := hm.near φ t k
  have hq := hm.near ψ t k.symm
  rw [q.price b t T ht, ← p.price b t T ht] at hq
  exact (add_le_add hp hq).trans (by linarith)

lemma agree_cut {u} (h : P.Seen u) : φ u = ψ u := by
  refine tendsto_nhds_unique_of_eventuallyEq (hm.pin_tendsto φ u)
    (hm.pin_tendsto ψ u) (.of_forall fun r => ?_)
  simp only [hm.pin]
  rw [agree p q r (by simp [h])]

lemma pressure {a b} (ha : P.Seen a) (hb : P.Seen b) (h : a ≤ b) (J : CutTilt (RankIcc h))
    (hJ : J.Uses (fun x => P.Seen x.1)) (fa fb ga gb) (t : ℝ) :
    (φ.slice h fa fb + J.degree).profit t = (ψ.slice h ga gb + J.degree).profit t := by
  let s := -t + J.weightSum
  have e := tendsto_nhds_unique_of_eventuallyEq (hm.fence φ a b s (J.refMap (·.1)))
    (hm.fence ψ a b s (J.refMap (·.1))) (.of_forall fun r => by
      dsimp only
      rw [agree p q _ (by simp [ha,hb,CutTilt.uses_refMap,Function.comp_def,hJ])])
  rw [hm.slice_optVal h fa fb, hm.slice_optVal h ga gb, EReal.coe_eq_coe_iff,
    agree_cut p q ha, add_left_inj, hm.profit, hm.profit,
    show -(s - J.weightSum) = t by simp [s]] at e
  exact e

end Hire
end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
