module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Wings
public import OAI.Combinatorics.Langlands.GapSup
public import OAI.NumberTheory.Langlands.Mor.MonicOn
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Pledged payout

Given relation R and possible target U (including any passive factor),
pledge that payout lands in U. Cylinder calculus shows
the sum of pledged ranks increases on sorting by passive morphisms.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {X E F G H I J K : N}

/-- Enlarge R by free E; impose via a payout on R that image is in
U (with the payee free). -/
def pledge (R : Sb (X ⊗ₒ I)) (f : Mor I J) (U : Sb (X ⊗ₒ E)) :=
  low (X ◁ₐ (E ◁ₐ f)) (sail R E) (wing U ⊤)

/-- R itself already after payout. -/
def matchin (R : Sb (X ⊗ₒ I)) (U : Sb (X ⊗ₒ E)) :=
  sail R E ⊓ wing U ⊤

namespace pledge

open Combinatorics.Langlands
open Wings
variable (R : Sb (X ⊗ₒ I)) (f : Mor I J)
variable (U : Sb (X ⊗ₒ E)) (V : Sb (X ⊗ₒ F))

lemma gap_le (V) :
    gap (pledge R f U) (pledge R f V) ≤ gap U V * len N J := by
  unfold pledge low
  refine (gap_inf₂ ..).trans ?_
  rw [gap_self, zero_add]
  exact (Mor.gap_pull ..).trans (by rw [wing_gap, Sb.rk_top])

lemma push :
    (X ◁ₐ (E ◁ₐ f)).push (pledge R f U) = matchin ((X ◁ₐ f).push R) U := by
  rw [pledge, low, matchin, ← sail_pushR, Mor.push_inf_pull]

lemma sail_kernel (E : N) :
    rk (sail R E ⊓ (X ◁ₐ (E ◁ₐ f)).pull ⊥) =
      rk (R ⊓ (X ◁ₐ f).pull ⊥) * len N E := by
  apply add_left_cancel (a := rk ((X ◁ₐ (E ◁ₐ f)).push (sail R E)))
  rw [← rk_drop,sail_pushR,sail_rank,sail_rank,← add_mul,← rk_drop]

lemma rank :
    rk (pledge R f U) = rk (matchin ((X ◁ₐ f).push R) U) +
      rk (R ⊓ (X ◁ₐ f).pull ⊥) * len N E := by
  rw [rk_drop (X ◁ₐ (E ◁ₐ f)), push, pledge, low, inf_assoc, inf_of_le_right
    (Mor.pull_mono _ bot_le), sail_kernel]

lemma exchange (g : Mor E F) :
    rk (pledge R f U) + rk (pledge R f V) ≤
      rk (pledge R f (low (X ◁ₐ g) U V)) + rk (pledge R f (high (X ◁ₐ g) U V)) := by
  rw [rank,rank,rank,rank, add_add_add_comm, add_add_add_comm _ (_ * _) _ (_ * _)]
  refine add_le_add ?_ le_rfl
  unfold matchin
  rw [← wing_low, ← wing_high, ← rk_sort (X ◁ₐ (g ▷ₐ J))]
  apply add_le_add
  · exact rk_mono (le_inf (inf_le_left.trans inf_le_left)
      (low_mono _ inf_le_right inf_le_right))
  · exact rk_mono (le_inf (sup_le ((Mor.push_mono _ inf_le_left).trans (sail_pushL ..))
      inf_le_left) (high_mono _ inf_le_right inf_le_right))

omit [Measured N] [TensorMeasured N] in
lemma mono {V} (h : U ≤ V) : pledge R f U ≤ pledge R f V :=
  low_mono _ le_rfl (wing_mono h le_rfl)

lemma push_weaker {g : Mor I K} (e : ∃ j, f ≫ₐ j = g) :
    (X ◁ₐ (E ◁ₐ g)).push (pledge R f U) ≤ wing U ⊤ := by
  obtain ⟨j,rfl⟩ := e
  rw [show X ◁ₐ (E ◁ₐ (f ≫ₐ j)) = X ◁ₐ (E ◁ₐ f) ≫ₐ X ◁ₐ (E ◁ₐ j) by strings,
    Mor.seq_push,push]
  refine (Mor.push_mono _ inf_le_right).trans ?_
  rw [wing_pushR]
  exact wing_mono le_rfl le_top

lemma sail_bound {V} (h : V ≤ sail R E) :
    rk V ≤ rk ((X ◁ₐ (E ◁ₐ f)).push V) + rk (R ⊓ (X ◁ₐ f).pull ⊥) * len N E := by
  conv_lhs => rw [rk_drop (X ◁ₐ (E ◁ₐ f))]
  rw [← sail_kernel]
  exact add_le_add le_rfl (rk_mono (inf_le_inf h le_rfl))

lemma bound {g : Mor I K} (e : ∃ j, f ≫ₐ j = g) :
    rk (pledge R f U) ≤ rk U * len N K + rk (R ⊓ (X ◁ₐ g).pull ⊥) * len N E :=
  (sail_bound R g inf_le_left).trans
    (add_le_add ((rk_mono (push_weaker R f U e)).trans (wing_top_rank U).le) le_rfl)

end pledge
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
