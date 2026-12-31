module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub

/-! # Underlying ranked limit category of an arithmetic ultralimit -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim

open scoped Ac Topology
open Filter


variable {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {s : Map T L}
variable [Serre.Available.{0}]
variable (l : ALim U R s)

abbrev plan (U : UFrame I) (R : I → Arith) :=
  U.ranked fun i => (R i).G

private theorem g_len (X : GSeq U R) :
    L.rank (l.g X) = len _ ((plan U R).q X) :=
  tendsto_nhds_unique (l.rank X) (U.ranked_transfers _ ((plan U R).q X))

theorem g_inverts : l.g.toAF.Inverts (plan U R).negligible.Weak := by
  apply Serre.inverts l.exact
  intro X h
  by_contra hX
  apply (L.rank_pos hX).ne'
  rw [l.g_len, (plan U R).len_eq]
  exact (congrArg ENNReal.toReal h).trans ENNReal.toReal_zero

@[instance_reducible]
def under : TFun (plan U R).cat L.G :=
  (plan U R).descT l.g l.g_inverts

theorem under_exact : l.under.toAF.Exact :=
  (plan U R).desc_exact l.g.toAF l.g_inverts l.exact

theorem under_len (X : (plan U R).cat) : L.rank (l.under X) = len _ X :=
  l.g_len ((plan U R).repr X)

theorem under_scales : l.under.toAF.Scales 1 where
  exact := l.under_exact
  len_mul X := by rw [one_mul]; exact l.under_len X
  nonneg := zero_le_one


theorem under_q_map {X Y : GSeq U R} (f : Mor X Y) :
    l.under.toAF.map ((plan U R).q.map f) = l.g.toAF.map f :=
  (plan U R).quo.desc_map l.g.toAF l.g_inverts f

theorem under_map (X Y : (plan U R).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    l.under.toAF.map ((plan U R).map X Y f) =
    l.g.toAF.map ((plan U R).raw X Y f) :=
  l.under_q_map _

theorem under_q_sub {X : GSeq U R} (A : Sb X) :
    l.under.toAF.sub ((plan U R).q.sub A) = l.g.toAF.sub A := by
  rw [← A.range_incl, (plan U R).q_exact.sub_range, l.under_exact.sub_range, l.exact.sub_range]
  exact congrArg Mor.range (l.under_q_map _)

theorem under_isEquiv : l.under.toAF.IsEquiv := by
  have hf := l.under_scales.faithful_one
  exact ⟨hf.full_of_sub_surjective (by
      intro X s
      obtain ⟨a, rfl⟩ := l.cuts ((plan U R).repr X) s
      exact ⟨(plan U R).q.sub (U.seqCut _ a), l.under_q_sub _⟩),
    hf,
    fun Y => by obtain ⟨X, i⟩ := l.eso Y; exact ⟨(plan U R).q X, i⟩⟩


omit [Serre.Available] in
theorem _root_.OAI.NumberTheory.Langlands.UFrame.seqSub_eq_seqCut
    {J : Type*} (W : UFrame J) {C : J → Ac} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
    (X : (W.ranked C).Seq) (a : ∀ i, Sb ((W.ranked C).eval i X)) :
    (W.ranked C).seqSub X a = W.seqCut X a := rfl

theorem under_sub (X : (plan U R).cat) (a : ∀ i, Sb (X.rep i)) :
    l.under.toAF.sub ((plan U R).sub X a) =
    l.gCut ((plan U R).repr X) a := by
  let Y := (plan U R).repr X
  refine (l.under_q_sub ((plan U R).seqSub Y a)).trans ?_
  exact congrArg _ (U.seqSub_eq_seqCut Y a)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim
