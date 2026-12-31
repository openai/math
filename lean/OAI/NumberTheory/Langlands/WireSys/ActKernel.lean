module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Kernel of an action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


variable {C : Ac} [Tensor C] {S : WireSys C} {G H : Type*} [Group G] [Group H]

namespace RightAct

variable (a : S.RightAct G)

/-- Elements acting as identity. -/
def kernel : Subgroup G where
  carrier := {g | ∀ {X} (p : S.pred X), a.act g p = p}
  one_mem' := fun _ => a.act_one_app _
  mul_mem' := fun hg hh _ p => (a.act_mul_app ..).trans (by rw [hg, hh])
  inv_mem' := fun {g} hg _ p => by exact (congrArg _ (hg p).symm).trans (a.act_inv_act g p)

instance : a.kernel.Normal where
  conj_mem x hx g _ p := by rw [act_mul_app, act_mul_app, hx, act_inv_act]

theorem inj_of_kernel (h : ∀ x ∈ a.kernel, x = 1) : Function.Injective a.act := by
  intro x y he
  exact mul_inv_eq_one.mp (h _ (fun p => by rw [act_mul_app, he, act_inv_act]))

theorem isClosed_kernel [TopologicalSpace G] (ha : a.IsContinuous) :
    IsClosed (a.kernel : Set G) := by
  have e : (a.kernel : Set G) = ⋂ (X : C) (p : S.pred X), {g | a.act g p = p} := by
    ext
    rw [Set.mem_iInter₂]
    rfl
  rw [e]
  exact isClosed_iInter fun _ => isClosed_iInter fun p => isClosed_eq (ha p) continuous_const

end RightAct

namespace SubRightAct

variable {a : S.SubRightAct G} {b : S.SubRightAct H} {f : G →* H}

theorem mem_kernel {g : G} :
    g ∈ a.action.kernel ↔ ∀ {X} (p : S.pred X), a.sub.mem p → a.eval g p = p := by
  constructor
  · intro h X p hp
    erw [eval_of_mem _ _ hp, h]
    rfl
  · intro h X p
    apply a.sub.incl.injective
    rw [← eval_incl, h _ (a.sub.incl_mem _)]

namespace QuotientAction

theorem sub_eq (q : a.QuotientAction b f) (hk : f.ker ≤ a.action.kernel) :
    b.sub = a.sub := by
  refine q.sub_le.antisymm ?_
  rw [← q.fix_ker]
  intro X p hp
  exact (a.mem_fix).mpr ⟨hp, fun g hg => mem_kernel.mp (hk hg) p hp⟩

theorem inj (q : a.QuotientAction b f) (hk : f.ker = a.action.kernel) :
    Function.Injective b.action.act := by
  apply RightAct.inj_of_kernel
  intro x
  obtain ⟨g, rfl⟩ := q.surjective x
  intro h
  have he := q.sub_eq hk.le
  change g ∈ f.ker
  rw [hk, mem_kernel]
  intro X p hp
  have hb : b.sub.mem p := he.symm ▸ hp
  exact (q.eval _ hb).trans (mem_kernel.mp h _ hb)

end QuotientAction

end SubRightAct

end OAI.NumberTheory.Langlands.WireSys
