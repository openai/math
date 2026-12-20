module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Chase

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config

variable {S : Scene} {K X A I : Type} [Field K]

lemma Match.sum {x y : I → Config S K X} {s : Finset I}
    (h : ∀ i ∈ s, Match (x i) (y i)) :
    Match (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Match.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {x : Config S K X}

lemma Match.omit_sum {y : I → Config S K X} {s : Finset I} (h : ∀ i ∈ s, Match x (x + y i)) :
    Match x (x + ∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact Match.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, ← add_assoc]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
      ((h i (by simp)).add_right _)

lemma Match.of_both {y : Config S K X} (h : Match x (x + y)) (k : Match y (y + x)) :
    Match x y :=
  h.trans (add_comm y x ▸ k.symm)

lemma RD.of_sum {y : I → Config S K X} {s : Finset I} {i : I} (hi : i ∈ s)
    {p : S.Site} {f : X → A} (h : RD (y i) p f) :
    RD (∑ j ∈ s, y j) p f := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  exact h.add

variable [Fintype I] {B : I → Type}

lemma Match.tuple (p : S.Site) (f : X → ∀ i, B i) :
    Match (∑ i, record p (fun a => f a i) : Config S K X) (record p f) := by
  apply Match.of_both
  · apply RD.holds
    intro a b h
    funext i
    exact (holds_sum (Finset.mem_univ i) holds_record) h
  · exact Match.omit_sum (fun i _ => ((RD.record_self (f := f)).comp (fun g => g i)).cert)

lemma RD.tuple {p : S.Site} {f : X → ∀ i, B i} (h : ∀ i, RD x p (fun a => f a i)) :
    RD x p f :=
  (Match.omit_sum (fun i _ => (h i).cert)).trans ((Match.tuple p f).add_left x)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
