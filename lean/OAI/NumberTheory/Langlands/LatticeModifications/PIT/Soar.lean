module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper

/-!
# Reaching down to any fixed depth
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {p : I → Film}
variable {X Y : ∀ i, (p i).C}
variable (f : ∀ i, Mor (X i) (Y i)) {T : ∀ i, Sb (Y i)}

theorem Footed.pull' (h : Footed U p T) : Footed U p (fun i => (f i).pull (T i)) := by
  obtain ⟨n,h⟩ := h
  refine ⟨n, h.mono fun i k => ?_⟩
  rw [← Mor.push_le_iff, Film.foot, ← Mor.range_seq,← Film.force_natural, Mor.range_seq]
  apply le_trans _ k
  rw [Film.foot,← Mor.push_top ((p i).force _ _)]
  exact Mor.push_mono _ le_top

namespace ridge

variable [Serre.Available.{0}]

abbrev seat (U : UFrame I) (p : I → Film) (X : ∀ i, (p i).C) := (ridge U p).obj X

abbrev fly := (ridge U p).plan.map (seat U p X) (seat U p Y) f

variable (U p) in
def level (Y : ∀ i, (p i).C) (n : ℕ) : Mor (seat U p Y) (seat U p Y) :=
  fly fun i => (p i).force (Y i) n

theorem soar (h : ((haze U p).fuse.map f).Epic) (t : Footed U p T) :
    (fly f).range ⊔ sub U p T = ⊤ := by
  apply top_unique
  unfold sub fly
  rw [← ULPlan.sub_range, ← ULPlan.sub_sup, ← (ridge U p).plan.sub_top]
  obtain ⟨n,t⟩ := t
  refine lift ⟨n,t.mono fun i k => k.trans le_sup_right⟩ ?_
  rw [cut,cut,Fuse.cut_sup,Fuse.cut_range,h.range,top_sup_eq]
  exact le_top

theorem soar_level (h : ((haze U p).fuse.map f).Epic) (n : ℕ) :
    (fly f).range ⊔ (level U p Y n).range = ⊤ := by
  unfold level
  erw [← (ridge U p).plan.sub_range (seat U p Y)]
  exact soar f h ⟨n,.of_forall fun _ => le_rfl⟩

theorem quoted (h : ((haze U p).fuse.map f).IsIso) {S : ∀ i, Sb (X i)} (s : Footed U p S)
    (t : Footed U p T)
    (e : ((haze U p).fuse.map f).push (cut U p S) = cut U p T) :
    (ridge U p).card.Tie (sub U p S).quot (sub U p T).quot := by
  refine (ridge U p).card.tie_of_quot ?_ (soar f h.epic t)
  rw [sub,fly,← ULPlan.sub_pull]
  apply lift_eq (t.pull' f) s
  rw [cut,Fuse.cut_pull, ← cut, ← e,h.monic.pull_push]

end ridge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
