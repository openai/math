module

public import OAI.NumberTheory.Langlands.Grid.Realized
import OAI.NumberTheory.Langlands.Grid.Realized.Gauge.Calibrate
import OAI.NumberTheory.Langlands.PairInd

/-!
# Cross-pairing criterion for a joint grid
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Grid

open Set MeasureTheory

variable {L Ω : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L}

open Realized

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Grid (ι → ℝ) L} {B : Grid (κ → ℝ) L}
  {X : ι → Realized A} {Y : κ → Realized B}

private theorem good (g : Gauge A)
    (rx : ∀ i, (X i).Is (fun ω => ω i)) (ht : g.T = ∑ i, X i)
    (h : g.p g.T ≤ ∑ i, g.q (X i)) {s} (hs : UpperEvent s) :
    g.Good (ind hs) := by
  refine Gauge.good_all (fun p : ι × ℚ => (rx p.1).event_gt p.2) ?_ ?_ hs
  · intro x y h i
    by_contra! he
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
    exact hq.asymm (h (i,q) hq')
  · exact fun p => (g.good_generators X ht h p.1).level (rx p.1) p.2

theorem compatible_of_pair
    (rx : ∀ i, (X i).Is (fun ω => ω i)) (b : L)
    (h : pairing (∑ i, X i).val (.ind b) ≤ ∑ i, pairing (X i).val (.ind b)) :
    A.Compatible b := by
  let g : Gauge A := ⟨∑ i, X i, _, _,
    price_pairing (.ind b), price_pairing (.ind b), fun _ => le_rfl⟩
  have hg {s} (hs : UpperEvent s) := good g rx rfl h hs
  have e {s} (hs : UpperEvent s) : g.p (ind hs) = rk (A.cut s ⊓ b) := by
    change pairing (Score2.ind _) (.ind _) = _
    rw [Score2.pairing_eq, Score2.toScore_ind, Score2.toScore_ind, Score.ind_pair_ind]
  apply (A.compatible_iff _).mpr
  intro s t hs ht
  rw [← e (hs.union ht), ← e (hs.inter ht), ← e hs, ← e ht,
    ← (hg _).add_eq (hg _), Gauge.ind_union_inter, (hg _).add_eq (hg _)]

private theorem compatible_cross
    (rx : ∀ i, (X i).Is (fun ω => ω i)) (ry : ∀ j, (Y j).Is (fun ω => ω j))
    (h : pairing (∑ i, X i).val (∑ j, Y j).val ≤ ∑ i, ∑ j, pairing (X i).val (Y j).val)
    {s} (hs : UpperEvent s) : B.Compatible (A.cut s) := by
  let g : Gauge A :=
    { T := ∑ i, X i
      p := fun Z => pairing Z.val (∑ j, Y j).val
      q := fun Z => ∑ j, pairing Z.val (Y j).val
      hp := price_pairing _
      hq := Price.sum Finset.univ fun j => price_pairing (Y j).val
      le := fun Z => by
        simp_rw [pairing_comm Z.val]
        exact (price_pairing Z.val).super_sum Finset.univ Y }
  apply compatible_of_pair ry
  simp_rw [pairing_comm _ (Score2.ind _)]
  exact (good g rx rfl h hs).eq.le

theorem joint_of_pair
    (rx : ∀ i, (X i).Is (fun ω => ω i)) (ry : ∀ j, (Y j).Is (fun ω => ω j))
    (h : pairing (∑ i, X i).val (∑ j, Y j).val ≤ ∑ i, ∑ j, pairing (X i).val (Y j).val) :
    ∃ K, Joint A B K := by
  apply exists_joint
  constructor
  · apply compatible_cross ry rx
    rw [pairing_comm, Finset.sum_comm]
    exact h.trans_eq (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => pairing_comm ..)
  · exact fun hs => compatible_cross rx ry h hs

end OAI.NumberTheory.Langlands.Grid
