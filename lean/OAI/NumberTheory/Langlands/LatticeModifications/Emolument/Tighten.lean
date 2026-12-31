module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Vigil.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shift
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import OAI.NumberTheory.Langlands.DepthCuts
import Mathlib.Tactic.Linarith

/-!
# Pay in actual windows

Raising is literally tightening; on both rooms the scalar push,
and even the preimage formula holds (with room in the paying width).
Salary width profile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter

set_option autoImplicit false

open scoped Ac
section
open Epic Depths Mirror

variable (g : Gear) {X : g.N} {S : g.c.Cut X} {h t : ℝ}

/-- Keep the salary within the physical window. -/
structure Affordable (S : g.c.Cut X) (t : ℝ) : Prop where
  keeps : (tau t _).pull ((tau t _).push S) = S
  wage : gap S ((tau t _).push S) = t * g.c.rank X

lemma fits (hp : 0 ≤ h) (tp : 0 ≤ t) (room : h+t ≤ g.c.W) (d : D h _ ≤ S) :
    Affordable g S t := by
  have flat : (len _).Flat g.c.W (⊥ : g.c.Cut X).quot := by
    refine ⟨(g.g.killed X).quot _, g.c.rank X, fun _ => ?_⟩
    rw [← cost_depth, bot_sup_eq, cost_quot]
    exact g.g.h _ _
  have recovers : (tau t _).pull ((tau t _).push S) = S := by
    have e := pull_slice _ hp tp flat room
    rw [bot_sup_eq, bot_sup_eq] at e
    rw [Mor.pull_push]
    exact sup_eq_left.mpr ((Mor.ker_le_pull ..).trans (e.le.trans d))
  refine ⟨recovers, ?_⟩
  have e := colength_pull ((tau t _).push S) t
  have cost : gap ⊤ (D t (g.g.ev X)) = t * g.c.rank X := by
    rw [cost_quot]
    exact (g.g.h X t).trans (by
      rw [min_eq_left ((le_add_of_nonneg_left hp).trans room), max_eq_left tp])
  have u := ((tau t _).push_le_range S).trans (tau_range ..).le
  rw [recovers, sup_eq_right.mpr u, cost] at e
  simp only [gap, top_inf_eq] at e
  rw [gap, inf_eq_right.mpr (push_tau_le _ _)]
  exact (show ∀ a b c d : ℝ, a-b = a-c-d → b-c = d by intros; linarith) _ _ _ _ e

end

namespace Vigil

open CategoryTheory.Langlands

open Supply Custodian Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {sc : Script} {P : Plate l E sc}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}


variable (v : Vigil x U y)

/-- Raising the paper by t gives an exact tightening relation between
the corresponding salary layers on the wire. Pay width profile too. -/
structure Exact (A : Badges) (j : I) (B : v.Strip A) (t : ℝ) : Prop where
  high : v.issue A (v.raise t A B) j = (tau t _).push (v.issue A B j)
  low : v.issue A (v.low A (v.raise t A B)) j =
    (tau t _).push (v.issue A (v.low A B) j)
  hi : ∀ u : ℝ, 0 ≤ u → u ≤ t + v.W →
    Affordable (v.gear j) (v.issue A B j) u
  lo : Affordable (v.gear j) (v.issue A (v.low A B) j) t

variable {v} {i j : I} {h t : ℝ} {A : Badges} {r : v.Fee} {B : v.Strip A}

lemma Backed.tightens
    (bk : v.Backed i j h) (hp : 0 ≤ h) (ok : v.ok i A) (tp : 0 ≤ t)
    (room : (h+t) + v.W ≤ (v.gear j).c.W)
    (f : v.Page (v.year i) A h r B) :
    v.Exact A j B t := by
  have wp : 0 ≤ v.W := bk.width ▸ (v.a.h j).pos.le
  have d := bk.delivered ok f
  refine ⟨bk.issue_raise ok t, ?_, fun u hu le => ?_, ?_⟩
  · rw [d.width]
    change v.issue A (v.raise v.W A _) j = _
    rw [bk.issue_raise ok, bk.issue_raise ok, ← Mor.seq_push,
      tau_nat, Mor.seq_push]
  · apply fits _ hp hu _ d.keeps
    rw [add_assoc] at room
    exact le_trans (add_le_add le_rfl le) room
  · have r' : h + v.W + t ≤ _ := (add_right_comm ..).le.trans room
    apply fits _ (add_nonneg hp wp) tp r'
    rw [d.width, ← tau_range, tau_add hp wp, Mor.range_seq, tau_range]
    exact Mor.push_mono _ d.keeps

/-- Simultaneous tightening in the year at the given height threshold. -/
theorem Painted.tightens [LocalCore C] [SemTensor C] [TailTensor C]
    (paint : v.Painted) (hp : 0 ≤ h) (tp : 0 ≤ t) :
    ∀ᶠ i in U.f, ∀ᶠ j in (v.year i).f, ∀ {A}, v.ok i A → ∀ {r B},
      v.Page (v.year i) A h r B → v.Exact A j B t := by
  filter_upwards [paint.backed h, paint.backed (h+t)] with i p q
  filter_upwards [p, q] with j p q A ok r B
  exact p.tightens hp ok tp q.wide

end Vigil
end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
