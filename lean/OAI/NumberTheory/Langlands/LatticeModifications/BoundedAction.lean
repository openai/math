module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action

/-! # Action at a bound -/

@[expose] public section
noncomputable section
universe u
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {u v w : List (Step n E)} {S T : Space k} {a b c : ℕ}

namespace bounded

variable (p k σ u v a)

abbrev path : bounded p k σ u a ⟶ chain p k u :=
  ι .. ≫ marked.forget ..

def after : pb (pair.fst p k u v) (path p k σ u a) ⟶ bounded p k σ v a :=
  lift (f := marked.next (ι ..) v) fun _ x => by
    have e : marked.next (ι p k σ u a) v ≫ marked.forget .. ≫ chain.tgt .. =
        pb.snd .. ≫ path .. ≫ chain.tgt .. := by
      rw [marked.next_forget_assoc, ← pair.condition_tgt, ← Category.assoc, pb.condition]
      rfl
    rw [marked.piece_mem]
    change Within a ((marked.next (ι p k σ u a) v ≫ marked.forget .. ≫ chain.tgt ..).app x) _
    rw [e]
    exact ((pb.snd ..).app x).property

variable {p k σ u v a} [ChowBM k] [Biv (Space k)]

def act : Corr p k u v →ₗ[ℚ] Op (bounded p k σ u a).toPt →ₗ[ℚ] Op (bounded p k σ v a).toPt :=
  (Op.bind (path ..) (after ..) rfl).flip

lemma act_degree {α : Corr p k u v} {x : Op (bounded p k σ u a).toPt} {i j : ℤ}
    (ha : α.HasDegree i) (hx : x.HasDegree j) :
    (act α x).HasDegree (j+i) :=
  hx.bind (h := toPt _) _ (after ..) rfl ha

end bounded

namespace MarkCH

variable [Finite E] [ChowBM k] [Biv (Space k)] [Good (pt k)] [ProperCancel (Space k)]
  [MarkActionLaws p k n E] [MarkProper p k n E]
  {W : Type u} [AddCommGroup W] [Module ℂ W] (ρ : J p k n σ →* Module.End ℂ W)

lemma act_inject (α : Corr p k u v) (x : Op (bounded p k σ u a).toPt) (m) :
    act ρ α (inject ρ x m) = inject ρ (bounded.act α x) m := by
  have hp := (MarkActionLaws.proper u v).base
    (pb.isPullback _ (bounded.path p k σ u a))
  have ht := proper_toPt hp bounded.proper
  erw [inject_eq, act_of, bounded.act, LinearMap.flip_apply, Op.bind_apply,
    inject_post _ _ ht, Op.thenAs_eval _ _ _ hp.rep, Op.base_eval]
  rfl

end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
