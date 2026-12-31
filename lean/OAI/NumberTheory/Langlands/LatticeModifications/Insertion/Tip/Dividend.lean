module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.EnergyCrop
import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.Comparison

/-!
# Tip discounts and crop yields

Energy lower bound using the **charge discounted per row**, not
merely a level set of rows with a set amount of discount. Allows
transfer via a single weighted degree.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip

open AG Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {M : Farm O}

/-- Geometric readiness of the three bills. -/
structure Ripe (T : Tip (VDivR M.param)) (L : EPicR M.special.gd) : Prop where
  apex : L - M.cl T.apex ∈ M.special.gd.weak
  shallow : L - M.cl T.shallow ∈ M.special.gd.weak
  deep : L - M.cl T.deep ∈ M.special.gd.weak

def dividend (T : Tip (VDivR M.param)) (C : Farm.Crop M) (L : EPicR M.special.gd) : ℝ :=
  ∑ i, (C.row i).eval (T.apex - T.shallow) * C.load (L - M.cl T.apex) i

namespace Ripe

variable {T : Tip (VDivR M.param)} {L : EPicR M.special.gd}
    (h : T.Ripe L) {δ : ℝ} (hδ : 0 ≤ δ)
include h hδ

private lemma extra {s} (hs : L - M.cl s ∈ M.special.gd.weak) :
    let b := (1 - δ - δ^2) • T.apex + δ^2 • T.deep + δ • s
    (L - M.cl b) - (1 - δ - δ^2) • (L - M.cl T.apex) ∈ M.special.gd.weak := by

  intro b
  have e : (L - M.cl b) - (1 - δ - δ^2) • (L - M.cl T.apex) =
      δ^2 • (L - M.cl T.deep) + δ • (L - M.cl s) := by
    simp only [b,map_add,map_smul]
    module
  rw [e]
  apply M.special.gd.weak.add_mem
  · exact M.special.gd.weak.smul_mem (sq_nonneg δ) h.deep
  · exact M.special.gd.weak.smul_mem hδ hs

variable (hp : 0 ≤ 1 - δ - δ^2)
include hp

private lemma both {s} (hs : L - M.cl s ∈ M.special.gd.weak) :
    let b := (1 - δ - δ^2) • T.apex + δ^2 • T.deep + δ • s
    M.adjust (L,b) ∈ M.special.gd.weak ∧
      M.adjust ((L,b) - (1 - δ - δ^2) • (L,T.apex)) ∈ M.special.gd.weak := by
  intro b
  rw [map_sub,map_smul]
  have e := h.extra hδ hs
  refine ⟨?_,e⟩
  rw [← sub_add_cancel (M.adjust (L,b)) ((1 - δ - δ^2) • (L - M.cl T.apex))]
  exact M.special.gd.weak.add_mem e (M.special.gd.weak.smul_mem hp h.apex)

lemma lower : L - M.cl (T.lower δ) ∈ M.special.gd.weak :=
  (h.both hδ hp h.shallow).1

lemma upper : L - M.cl (T.upper δ) ∈ M.special.gd.weak :=
  (h.both hδ hp h.apex).1


lemma gain {C : Farm.Crop M} (hc : C.Honest) {t : ℝ} (ht : 0 ≤ t)
    (nonneg : ∀ i, 0 ≤ (C.row i).eval (T.apex - T.shallow)) :
    δ * (1 - δ - δ^2)^C.dim * (t * T.dividend C L) ≤ C.delta t L (T.lower δ) (T.upper δ) := by
  rw [← hc.sheet_energy]
  refine Worksheet.le_energy _ (fun k hk => ?_)
  rw [dividend,← mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [hc.sheet_eval,Prod.snd_sub]
  dsimp only
  rw [Tip.difference,map_smul,smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (b := (1 - δ - δ^2)^C.dim * C.load (L - M.cl T.apex) i)
    ?_ (mul_nonneg ht (mul_nonneg hδ (nonneg i))))
  · exact le_of_eq (by ring)
  have q := hc.sheet_charge t (L,T.apex) i
  change _ = C.load (L - M.cl T.apex) i at q
  rw [← q,← hc.sheet_dim t]
  refine (hc.sheet_positive t i).charge_le_cup (v := (L,T.apex)) h.apex hp ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with lo|hi
    · rw [(List.mem_replicate.mp lo).2]
      exact h.both hδ hp h.shallow
    · rw [(List.mem_replicate.mp hi).2]
      exact h.both hδ hp h.apex
  · simpa using Nat.sub_add_cancel hk

end Ripe
end OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip
