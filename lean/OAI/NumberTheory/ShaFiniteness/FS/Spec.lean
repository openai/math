module

public import OAI.NumberTheory.ShaFiniteness.FS.Rank
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Basic consequences of SpecAction and SpecRank
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Op Stage Obj Function OAI.NumberTheory.HeckeWeil.AR

variable {C : Stage} {V : C.Obj}

lemma Stage.Obj.Hom.bijective_of_len_range [C.Strict] {f : V ⟶ₒ V}
    (h : len f.range = V.vol) : Bijective f := by
  have e : len f.range + len f.ker = V.vol := by simpa using f.rank ⊤
  refine ⟨ker_eq_bot.mp ?_, range_eq_top.mp (eq_of_len_eq le_top h)⟩
  symm
  refine eq_of_len_eq bot_le ?_
  symm
  simpa [h] using e.symm

variable {S : NSA.Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]
  {n : ℕˢ} {act : Op S K G → (V ⟶ₒ V)} (h : SpecAction n act) {a b : Op S K G}

include h in
lemma SpecAction.commute (ha : a.Rat n) (hb : b.Rat n) (hc : Commute a b) :
    Commute (act a) (act b) := by
  rw [Commute, SemiconjBy, ← h.mul ha hb, ← h.mul hb ha, hc.eq]

lemma SpecRank.bijective [Nonempty S] [C.Strict] (r : SpecRank n act)
    (ha : a.Rat n) (hp : a.Pure) (hu : IsUnit a) : Bijective (act a) :=
  Hom.bijective_of_len_range <| by rw [r.range ha hp, hp.rank_one hu, mul_one]

variable [NumberField K]
include h

lemma SpecAction.neg (ha : a.Rat n) : act (-a) = -act a := by
  rw [eq_neg_iff_add_eq_zero, ← h.add ha.neg ha, neg_add_cancel, h.zero]

lemma SpecAction.sub (ha : a.Rat n) (hb : b.Rat n) :
    act (a-b) = act a - act b := by
  rw [sub_eq_add_neg, h.add ha hb.neg, h.neg hb, sub_eq_add_neg]

variable [Fits S n]

lemma SpecAction.sum {ι : Type*} {f : ι → Op S K G} {s : Finset ι}
    (hf : ∀ i ∈ s, (f i).Rat n) : act (∑ i ∈ s, f i) = ∑ i ∈ s, act (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [h.zero]
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hf
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      h.add hf.1 (rat_sum hf.2), ih hf.2]

end OAI.NumberTheory.ShaFiniteness
