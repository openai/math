module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.State
public import OAI.NumberTheory.Langlands.NFlag.Distance
public import OAI.NumberTheory.Langlands.NFlag.SbFlag

/-!
# States of natural-score flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands

variable {L : Type*}

def LatticeModifications.Walk.usualRank [Lattice L] [Ranked L] : RankFn L :=
  ⟨rk, rk_strictMono.monotone, rk_sup_add_rk_inf⟩

namespace NFlag
open LatticeModifications.Walk Finset

variable {n : ℕ}

section
variable [PartialOrder L] [BoundedOrder L] (F : NFlag n L)

/-- Read with level reversed: index i corresponds to score ≥ −i. -/
def state : State L where
  toFun i := F.ge (-i).toNat
  mono' := fun _ _ h => F.anti (by omega)
  eventually_bot' := (Filter.eventually_lt_atBot (-(n : ℤ))).mono (fun i hi => F.ge_eq_bot (by omega))
  eventually_top' := (Filter.eventually_ge_atTop 0).mono (fun i hi => by
    rw [show (-i).toNat = 0 by omega, at_zero])

lemma state_apply (i : ℤ) : F.state i = F.ge (-i).toNat := rfl

@[simp] lemma state_neg_cast (i : ℕ) : F.state (-i) = F.ge i := by simp [state_apply]

lemma state_top {i : ℤ} (hi : 0 ≤ i) : F.state i = ⊤ := by
  rw [state_apply, show (-i).toNat = 0 by omega, at_zero]

lemma state_bot {i : ℤ} (hi : i < -(n : ℤ)) : F.state i = ⊥ := F.ge_eq_bot (by omega)

end

private lemma sum_convert (v : ℤ → ℝ)
    (h : ∀ i, (0 ≤ i ∨ i < -(n : ℤ)) → v i = 0) :
    ∑ᶠ i, v i = ∑ i ∈ range n, v (-((i+1 : ℕ) : ℤ)) := by
  rw [finsum_eq_sum_of_support_subset v (s := Ico (-(n : ℤ)) 0)]
  · symm
    refine sum_nbij' (fun i => -((i+1 : ℕ) : ℤ)) (fun i => (-i).toNat - 1)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;> simp only [mem_range,mem_Ico] <;> omega
  · intro i hi
    change i ∈ Ico _ _
    simp only [mem_Ico]; by_contra! h'
    exact hi (h _ (by omega))

section
variable [Lattice L] [BoundedOrder L] [Ranked L] (F G : NFlag n L)

lemma tr_state : F.state.tr rk = F.tr := by
  rw [State.tr, sum_convert (n := n)]
  · unfold tr mass
    refine sum_congr rfl (fun i _ => ?_)
    rw [state_neg_cast, State.ref_apply, ite_eq_right (by omega)]
  · rintro i (h|h)
    · rw [state_top _ h,State.ref_apply,ite_eq_left h,sub_self]
    · rw [state_bot _ h,State.ref_apply,ite_eq_right (by omega),sub_self]

lemma d1_state : F.state.d1 G.state usualRank = F.d1 G := by
  rw [State.d1_eq, sum_convert (n := n)]
  · simp only [state_neg_cast,d1,rdist_eq]
    rfl
  · rintro i (h|h)
    · rw [F.state_top h,G.state_top h,sup_idem,inf_idem,sub_self]
    · rw [F.state_bot h,G.state_bot h,sup_idem,inf_idem,sub_self]

end

variable {C : Ac} [Abel C] {X Y : C} {F : NFlag n (Sb X)} {G : NFlag n (Sb Y)}
  {f : Mor X Y} {k : ℕ}

lemma loss_iff_state : Loss f F G k ↔ ∀ i : ℤ, f.Sends (F.state i) (G.state (i+k)) := by
  constructor
  · intro h i
    rcases le_or_gt 0 (i+k) with hi|hi
    · rw [state_top _ hi,Mor.sends_iff_push]; exact le_top
    rw [state_apply,state_apply, show (-i).toNat = (-(i+k)).toNat + k by omega]
    exact h _
  · intro h j
    specialize h (-((j+k : ℕ) : ℤ))
    rwa [show -((j+k : ℕ) : ℤ) + k = -(j : ℤ) by omega,state_neg_cast,state_neg_cast] at h

lemma loss_aid_iff_state {G : NFlag n (Sb X)} :
    Loss (aid X) F G k ↔ F.state ≤ G.state.shift k := by
  rw [loss_iff_state]; simp only [Mor.sends_aid_iff]; rfl

lemma state_along (F : NFlag n (Sb X)) (e : IsoA X Y) :
    (F.along e).state = State.liftIso e.sub F.state := by
  ext; rfl

end NFlag
end OAI.NumberTheory.Langlands
