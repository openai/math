module

public import OAI.NumberTheory.Langlands.Staging
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono

/-!
# Epoch fork

Particularly useful band for a staged mission. Deck epochs are either
cut before staging, even before the branch, or are cut at the end.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Supply.TempoBand

def byEpoch (P : U.Epoch → Prop) : TempoBand U where
  time t := t.Valid ∧ P t.regime.lo
  valid h := h.1
  mix s t h := ⟨s.1.hybrid t.1 h,t.2⟩

lemma Over.epoch {P : U.Epoch → Prop} {d : Deck U} {F : Face}
    (h : (byEpoch P).Over d F) : P d.epoch :=
  (h.all _ (h.valid.first_mem h.nonempty)).2

end Supply.TempoBand

namespace Rush

/-- Fork: old epoch (from a tempo in the band) or final epoch. -/
def Fork (b : U.Branch V) (β : TempoBand U) (E : (stage V).Epoch) : Prop :=
  (∃ t : Tempo U, β.time t ∧ E = (t.roll (staged b)).regime.lo) ∨
    E = (finalTempo V).regime.lo

abbrev fork (b : U.Branch V) (β : TempoBand U) :=
  TempoBand.byEpoch (Fork b β)

variable {b : U.Branch V} {β : TempoBand U}

lemma fork_rolls {t : Tempo U} (h : β.time t) :
    (fork b β).time (t.roll (staged b)) :=
  ⟨(β.valid h).play _, .inl ⟨_,h,rfl⟩⟩

lemma fork_final (valid : tempo.Valid) : (fork b β).time (finalTempo V) :=
  ⟨finalTempo_valid valid, .inr rfl⟩

lemma Fork.blend {E} (h : Fork b β E) (x : StageIdx J) :
    (∀ P : J → Prop, (∀ i, ∀ᶠ j in (b.over i).f, P j) →
      ∀ᶠ y in (E.inn x).f, P y.1) ∨
    (∀ᶠ y in (E.inn x).f, y.1 = x.1) := by
  rcases h with ⟨t,_,rfl⟩ | rfl
  · left
    intro P hp
    apply (staged b).eventually_after_iff.mpr
    refine .of_forall fun i => ?_
    exact (b.eventually_trans_iff _).mpr ((hp i).mono fun _ a =>
      (UFrame.Branch.eventually_left_iff _).mpr (.of_forall fun _ => a))
  · right
    change ∀ᶠ _ in (tempo.regime.lo.inn x.2).f, x.1 = x.1
    exact .of_forall fun _ => rfl

end Rush
end OAI.NumberTheory.Langlands.LatticeModifications
