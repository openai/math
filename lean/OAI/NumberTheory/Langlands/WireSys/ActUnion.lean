module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
public import OAI.NumberTheory.Langlands.WireSys.Emb.PairCover.Glue
import OAI.NumberTheory.Langlands.WireSys.Order
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActInclusion

/-! Directed supremum of actions on subsystems. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

variable {C : Ac} [Tensor C] {S : WireSys C} {ι : Sort*}

theorem Sub.pairCover_iSup [Nonempty ι] {U : ι → S.Sub} (hd : Directed (· ≤ ·) U) :
    Emb.PairCover (fun i => Sub.inclusion (le_iSup U i)) := by
  intro X p q
  obtain ⟨i, hp⟩ := (Sub.mem_iSup_of_directed hd).mp ((⨆ i, U i).incl_mem p)
  obtain ⟨j, hq⟩ := (Sub.mem_iSup_of_directed hd).mp ((⨆ i, U i).incl_mem q)
  obtain ⟨k, hi, hj⟩ := hd i j
  exact ⟨k, ⟨_, hi hp⟩, ⟨_, hj hq⟩, rfl, rfl⟩

namespace SubRightAct

variable {G : Type*} [Monoid G] {a : ι → S.SubRightAct G}

theorem sub_directed (hd : Directed (· ≤ ·) a) :
    Directed (· ≤ ·) (fun i => (a i).sub) := by
  intro i j
  obtain ⟨k, hi, hj⟩ := hd i j
  exact ⟨k, hi.1, hj.1⟩

variable [Nonempty ι]

theorem exists_union (hd : Directed (· ≤ ·) a) :
    ∃ r : (⨆ i, (a i).sub).sys.RightAct G, ∀ i, a i ≤ ⟨_, r⟩ := by
  let U := ⨆ i, (a i).sub
  let f (i) := Sub.inclusion (le_iSup (fun i => (a i).sub) i)
  have hf : Emb.PairCover f := Sub.pairCover_iSup (sub_directed hd)
  have h (g : G) : ∃ r : U.sys.Emb U.sys, ∀ i,
      r.comp (f i) = (f i).comp ((a i).action.act g) := by
    apply hf.glue
    intro i j X p q hpq
    obtain ⟨k, hi, hj⟩ := hd i j
    have e : (a i).sub.incl p = (a j).sub.incl q := congrArg U.incl.app hpq
    apply U.incl.injective
    change (a i).sub.incl ((a i).action.act g p) = (a j).sub.incl ((a j).action.act g q)
    rw [← eval_incl, ← eval_incl, hi.2 g ((a i).sub.incl_mem p), hj.2 g ((a j).sub.incl_mem q), e]
  choose r hr using h
  refine ⟨⟨r, hf.ext ?_, fun g h => hf.ext ?_⟩,
    fun i => le_of_act_inclusion (le_iSup (fun i => (a i).sub) i) (fun g => hr g i)⟩
  · intro i
    rw [hr, Emb.id_comp, RightAct.act_one, Emb.comp_id]
  · intro i
    rw [hr, Emb.comp_assoc, hr, ← Emb.comp_assoc (r h), hr, Emb.comp_assoc, RightAct.act_mul]

/-- Directed union. -/
@[expose, instance_reducible] def union (hd : Directed (· ≤ ·) a) : S.SubRightAct G :=
  ⟨_, (exists_union hd).choose⟩

variable (hd : Directed (· ≤ ·) a)

theorem le_union (i : ι) : a i ≤ union hd := (exists_union hd).choose_spec i

@[simp] theorem sub_union : (union hd).sub = ⨆ i, (a i).sub := rfl

theorem mem_union {X : C} {p : S.pred X} :
    (union hd).sub.mem p ↔ ∃ i, (a i).sub.mem p :=
  Sub.mem_iSup_of_directed (sub_directed hd)

theorem union_le {b : S.SubRightAct G} (h : ∀ i, a i ≤ b) : union hd ≤ b := by
  refine ⟨iSup_le fun i => (h i).1, ?_⟩
  intro g X p hp
  obtain ⟨i, hp⟩ := (mem_union hd).mp hp
  exact ((le_union hd i).2 g hp).symm.trans ((h i).2 g hp)

theorem isContinuous_union [TopologicalSpace G] (ha : ∀ i, (a i).IsContinuous) :
    (union hd).IsContinuous := by
  apply isContinuous_iff.mpr
  intro X p hp
  obtain ⟨i, hp⟩ := (mem_union hd).mp hp
  simpa only [(le_union hd i).2 _ hp] using (ha i).eval p

end SubRightAct
end OAI.NumberTheory.Langlands.WireSys
