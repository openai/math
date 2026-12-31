module

public import OAI.NumberTheory.Langlands.Win.WinRoom
import OAI.NumberTheory.Langlands.Win.Stage.WinGlue
import OAI.NumberTheory.Langlands.BT.ExistsCompletion

/-!
# Obtaining rooms by completion

First glue bounded windows by direct limit; pass to metric completion.
No new points in scalar intervals because the subobject lattices were
already rank-complete.
-/

namespace OAI.NumberTheory.Langlands.Win

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]

private def Copy (Y : BT.Space.{0}) := Y.Pt

private theorem closed_range (B : C) {Y : BT.Space.{0}} (g : Sb B → Y)
    (h : ∀ U V, rdist (g U) (g V) = dist U V) : IsClosed (Set.range g) := by
  -- Use a metric synonym.
  let Y' := Copy Y
  let : MetricSpace Y' := Ranked.metricSpace Y
  let j : Y → Y' := id
  have hj : Continuous j := by
    exact (LipschitzWith.of_dist_le_mul
      (K := ⟨_, Real.sqrt_nonneg (BT.mass Y)⟩) (f := j) (fun _ _ => BTMetric.rdist_le_dist ..)).continuous
  have hi : Isometry (j ∘ g) := Isometry.of_dist_eq h
  exact hi.isClosedEmbedding.isClosed_range.preimage hj

private theorem complete_room {X : Win C} (t : Stage X)
    (Y : BT.Space.{0}) [CompleteSpace Y] (g : t.Ground → Y)
    (zero : g 0 = 0)
    (sup : ∀ x y, g (x ⊔ y) = g x ⊔ g y)
    (inf : ∀ x y, g (x ⊓ y) = g x ⊓ g y)
    (rank : ∀ x, rk (g x) = rk x)
    (sh : ∀ x s, g (BT.shift x s) = BT.shift (g x) s)
    (dense : DenseRange g) : Nonempty (Room t.clock t.rate) := by
  have mass : BT.mass Y.Pt = t.rate := by
    have h := rank (BT.shift 0 1)
    rw [sh, rk_shift, rank, rk_shift, add_right_inj, mul_one, mul_one] at h
    exact h
  have scalar (s) : g (t.scalar s) = BT.shift 0 s := by
    rw [← t.shift_origin, sh, zero]
  have le {x y} : g x ≤ g y ↔ x ≤ y := by
    rw [← gap_eq_zero, gap, rank, ← inf, rank]
    exact gap_eq_zero
  let clip (a b : ℝ) (x : Y) := x ⊓ g (t.scalar b) ⊔ g (t.scalar a)
  let send {a b} (U : Sb (X a b)) := g (t.send U)
  have dist {a b} (U V : Sb (X a b)) : rdist (send U) (send V) = dist U V := by
    change gap (g _) (g _) + gap (g _) (g _) = gap U V + gap V U
    simp [gap, ← inf, rank]

  have exists_cut (a b) (x) : ∃ U : Sb (X a b), send U = clip a b x := by
    have := BTMetric.topologicalLattice Y
    have hc : Continuous (clip a b) := (continuous_id.inf continuous_const).sup continuous_const
    refine dense.induction_on x
      (show IsClosed (_ ⁻¹' Set.range send) from (closed_range _ _ dist).preimage hc) (fun z => ?_)
    have l : t.send (⊥ : Sb (X a b)) ≤ z ⊓ t.scalar b ⊔ t.scalar a := by
      rw [t.send_bot]
      exact le_sup_right
    obtain ⟨U, hu⟩ := t.send_surj _ l (by
      rw [t.send_top]
      exact sup_le (inf_le_of_right_le (t.scalar_mono (le_max_right ..)))
        (t.scalar_mono (le_max_left ..)))
    exact ⟨U, by unfold send; rw [hu, sup, inf]⟩
  choose cut hcut using exists_cut
  have le' {a b} {U V : Sb (X a b)} : send U ≤ send V ↔ U ≤ V := le.trans t.send_le
  refine ⟨{
    law := t.law
    Pt := Y
    rankCC := BTMetric.rankCC Y
    rk_zero := by
      rw [← zero, rank]
      change rk (t.send _) = _
      rw [Stage.rk_send, Sb.rk_bot, mul_zero, add_zero]
    mass := mass
    lift := send
    cut := cut
    rk_lift := fun U => (rank _).trans (t.rk_send U)
    lift_le := le'
    cut_lift := ?_
    lift_cut := fun a b x => by rw [← scalar, ← scalar]; exact hcut a b x
    lift_push := fun h k U => by unfold send; rw [t.send_push h k, sup, scalar]
    lift_pull := fun h k l U => by unfold send; rw [t.send_pull h k l, inf, scalar]
    lift_move := fun s _ _ U => by unfold send; rw [← t.shift_send, sh]
  }⟩
  intro a b U
  rw [le_antisymm_iff, ← le', ← le', ← le_antisymm_iff, hcut]
  unfold clip send
  rw [← inf, ← sup]
  congr 1
  rcases le_total a b with h|h
  · rw [← t.send_top_of_le h, ← t.send_bot a b, Stage.inf_send, Stage.sup_send]
    simp
  · rw [t.send_degen h]
    exact sup_eq_right.mpr inf_le_left

public theorem roomAPI : RoomAPI where
  nonempty {C} _ _ _ {X} c r h := by
    let t : Stage X := ⟨r,h,c⟩
    obtain ⟨Y,hY,f,e,d⟩ := BT.exists_completion t.Ground
    exact complete_room t Y f e.zero e.sup e.inf e.rk e.shift d

end OAI.NumberTheory.Langlands.Win
