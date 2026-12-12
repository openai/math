module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.UnitaryProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.Surface

/-! # Transferring replica estimates through bulb projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open Matrix StateSpace

variable {A : Arena} {ι J : Type} {j n : ℕ}

/-- Stack rows into repeated wires. -/
abbrev stacker : (J → box ι n) ≃ box (J × ι) n :=
  (radial n).rows.symm.toEquiv

/-- Processed labels in the repeated test. -/
def processed {Y : Type}
    (p : Equiv.Perm (box (J × ι) n))
    (s : Y → box (J × ι) n)
    (yx : Y × (J → box ι n)) :=
  p (stacker yx.2 - s yx.1)

/-- Charging new query vector. -/
def collect [Fintype ι] {Y : Type} (q : Query ι)
    (p : Equiv.Perm (box (J × ι) n))
    (s : Y → box (J × ι) n)
    (yx : Y × (J → box ι n)) : J → ℂ :=
  fun j => ask q (stacker.symm (processed p s yx) j)

namespace Meter.Laws

variable [Fold A] {m : Meter A} {k toll} (L : Laws m k toll)
include L
variable {X Q : Type} [Alphabet Q]

lemma is_fee_div (u : ℝ) (p : X → Q → ℂ) {r : ℝ} (hr : 1 ≤ r) :
    Fee 2 (fun a => m.fee u a p / r) := by
  have rp := zero_lt_one.trans_le hr
  constructor
  · refine LipschitzWith.of_dist_le_mul (fun a b => ?_)
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos rp]
    apply (div_le_self (abs_nonneg _) hr).trans
    rw [abs_sub_le_iff, NNReal.coe_ofNat]
    exact ⟨by linarith [L.lip u a b p],
      by linarith [L.lip u b a p, dist_comm b a]⟩
  · intro d
    simp only [div_le_iff₀ rp]
    exact L.convex_fee ..

lemma is_fee (u : ℝ) (p : X → Q → ℂ) : Fee 2 (fun a => m.fee u a p) := by
  simpa using L.is_fee_div u p le_rfl

variable [Fintype ι]

lemma withPool {r : ℕ} (t : Therm) (v : A (innerLabels ι r))
    (q : Query ι) (w : Q → ℂ) (p : Equiv.Perm (box (StateBlocks j × ι) n)) (b : ℝ)
    (h : ∀ {Y : Type} [Alphabet Y] (s : Y → box (StateBlocks j × ι) n),
      m.fee t.u (A.anchor Y t.u ⊠ copies j (raw t v n))
        (choir (collect q p s) (chorus _ w)) ≤
          b * √(Nat.card (StateBlocks j))) :
    WithPool 2 t v p (fun a => m.fee t.u a (tone (ask q) w)) b := by
  intro Y _
  have one : (1 : ℝ) ≤ √(Nat.card (StateBlocks j)) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast (@Nat.card_pos (StateBlocks j) _ _)
  refine ⟨_, L.is_fee_div t.u
    (fun yx => chant j (tone (ask q) w) (stacker.symm yx.2)) one, ?_, ?_⟩
  · intro x
    erw [L.packRight _ _ _ (fun x => chant j (tone (ask q) w) (stacker.symm x))]
    change m.fee _ (A.foldMany 0 j (run stacker.symm x)) _ ≤ _
    erw [L.fee_fold, L.fee_run]
  · intro s
    have move : A.anchor Y t.u ⊠ rawPile t v j n =
        run ((Equiv.refl Y).prodCongr stacker)
          (A.anchor Y t.u ⊠ copies j (raw t v n)) := by
      change _ = run ((idG : Y ⇝ Y) ⨷ stacker) _
      rw [run_par, run_id]
      rfl
    rw [div_le_iff₀ (zero_lt_one.trans_le one), poolTurn, move,
      L.fee_run, L.fee_run, L.fee_run]
    exact h s

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
