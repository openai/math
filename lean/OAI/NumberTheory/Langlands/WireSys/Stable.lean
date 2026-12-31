module

public import OAI.CategoryTheory.Langlands.WitnessAPI.WitnessAPI
public import OAI.NumberTheory.Langlands.WireSys.ActKernel
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SubFixAttained
import OAI.NumberTheory.Langlands.WireSys.OrbitTag
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularQuotient
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Stable subsystems between a fixed system and the full system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open CategoryTheory.Langlands

open scoped Ac


open _root_.Topology

namespace SubRightAct

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  [S.Independent] [S.HasTransverse] [WitnessAPI]
  {G H : Type} [Group G] [TopologicalSpace G]
  (tails : Transverse.Tails S.mass)
  {a b : S.SubRightAct G} [a.sub.sys.Attained] [b.sub.sys.Attained]

include tails

/-- Descent to a subaction, given second countability of the effective quotient
on that subaction. -/
theorem stable_eq_quotient [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [SecondCountableTopology H] [CompactSpace H]
    (hb : b.IsContinuous) (hab : a ≤ b) (hfix : b.fix Set.univ ≤ a.sub)
    (f : G →* H) (hf : IsQuotientMap f) (hk : f.ker = a.action.kernel) :
    a.sub = b.fix a.action.kernel := by
  let A := a.desc f hf.surjective
  let B := b.desc f hf.surjective
  have ha := hb.of_le hab
  have q : a.QuotientAction A f := a.quotientAction_desc f _
  have r : b.QuotientAction B f := b.quotientAction_desc f _
  have h : A ≤ B := (r.le_iff A).mpr (q.comp_le.trans hab)
  have ea := q.sub_eq hk.le
  rw [← hk, r.fix_ker, ← ea]

  have : A.sub.sys.Attained := by rw [ea]; infer_instance
  have : B.sub.sys.Attained := r.fix_ker ▸ b.attained_fix _
  borelize H
  obtain ⟨X, hx, m, _, hm, hv⟩ :=
    WitnessAPI.regular_sub tails A (ha.desc f hf) (q.inj hk)
  have hl : A.RegularLabel m := ⟨hx.symm ▸ zero_lt_one, hm, hv⟩
  refine h.1.antisymm ((hl.extendAction h).generate (hb.desc f hf)
    hm A.sub.attainClosed_of_attained ?_)
  rwa [← r.fix_preimage Set.univ trivial, Set.preimage_univ, ea]

theorem stable_eq [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    (hb : b.IsContinuous) (hab : a ≤ b) (hfix : b.fix Set.univ ≤ a.sub) :
    a.sub = b.fix a.action.kernel := by
  have : IsClosed (a.action.kernel : Set G) := a.action.isClosed_kernel (hb.of_le hab)
  exact stable_eq_quotient tails hb hab hfix (QuotientGroup.mk' _)
    (QuotientGroup.isQuotientMap_mk _) (QuotientGroup.ker_mk' _)

end SubRightAct

namespace RightAct

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  [S.Attained] [S.Independent] [S.HasTransverse] [WitnessAPI]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G]

theorem stable_eq (tails : Transverse.Tails S.mass)
    {a : S.RightAct G} (ha : a.IsContinuous) {U : S.Sub}
    (hu : U.AttainClosed) (hs : a.Stable U) (h : a.fix Set.univ ≤ U) :
    U = a.fix (a.restrict hs).kernel := by
  let A : S.SubRightAct G := ⟨U, a.restrict hs⟩
  have ht : a.Stable ⊤ := fun _ _ _ _ => trivial
  let B : S.SubRightAct G := ⟨⊤, a.restrict ht⟩
  have le : A ≤ B := by
    refine ⟨le_top, fun g X p hp => ?_⟩
    rw [A.eval_of_mem _ hp, B.eval_of_mem _ trivial]
    rfl
  have : A.sub.sys.Attained := hu.attained
  have : B.sub.sys.Attained := Sub.attainClosed_top.attained
  have e (g) {X} (p : S.pred X) : B.eval g p = a.act g p :=
    B.eval_of_mem _ trivial
  have ef (s) : B.fix s = a.fix s := by
    ext
    rw [SubRightAct.mem_fix, mem_fix]
    simp only [e]
    exact and_iff_right trivial
  exact (SubRightAct.stable_eq (a := A) (b := B) tails (ha.restrict ht) le ((ef _).symm ▸ h)).trans (ef _)

end RightAct

end OAI.NumberTheory.Langlands.WireSys
