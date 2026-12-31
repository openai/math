module

public import OAI.NumberTheory.Langlands.Search.Tile.Tube.Forward
import OAI.Combinatorics.Langlands.GapSup
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Tight footprints at capacity

A legal family of replicated stamps within the charge bound is tight. On a
jet axis we need directness also modulo the tube bottom. To see this, extend
to full capacity: the jet pieces then generate the whole raw part, and their
relative widths still add.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile.Tube

open Combinatorics.Langlands

variable {g n : ℕ} {L : Type} [CompleteLattice L] [Ranked L]
  {α : Type} [Fintype α]

private lemma shrink {X : L} {f g : α → L}
    (he : (∑ k, gap (g k) X) ≤ gap (⨆ k, g k) X) (h : ∀ k, f k ≤ g k) :
    (∑ k, gap (f k) X) ≤ gap (⨆ k, f k) X := by
  have hm := gap_redundancy_mono Finset.univ f g X (fun k _ => le_sup_of_le_left (h k))
  rw [Finset.sup_univ_eq_iSup, Finset.sup_univ_eq_iSup] at hm
  exact sub_nonpos.mp (hm.trans (sub_nonpos.mpr he))

private lemma shrink_rank [CutOK L] {f g : α → L}
    (he : rk (⨆ k, g k) = ∑ k, rk (g k)) (h : ∀ k, f k ≤ g k) :
    (∑ k, rk (f k)) ≤ rk (⨆ k, f k) := by
  simpa [gap, rk_bot] using
    shrink (X := ⊥) (by simpa [gap, rk_bot] using he.symm.le) h

private lemma pad [Nonempty α] {t : α → ℝ}
    (hn : ∀ k, 0 ≤ t k) (h : ∑ k, t k ≤ 1) :

    ∃ u : α → ℝ, (∀ k, t k ≤ u k) ∧ (∑ k, u k) = 1 ∧
      ∀ k, u k ∈ Set.Icc 0 1 := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty α›
  let u (k) := t k + if k = k₀ then 1 - ∑ i, t i else 0
  have hu k : t k ≤ u k := by
    apply le_add_of_nonneg_right
    split
    · exact sub_nonneg.mpr h
    · exact le_rfl
  have h0 k : 0 ≤ u k := (hn k).trans (hu k)
  have he : (∑ k, u k) = 1 := by simp [u, Finset.sum_add_distrib]
  exact ⟨u, hu, he, fun k => ⟨h0 k, (Finset.single_le_sum
    (fun i _ => h0 i) (Finset.mem_univ k)).trans_eq he⟩⟩

namespace OK
variable [CutOK L] {p : Tube g n L} {w : World g n L}

lemma jets_capacity {i : Fin g} (hp : p.OK w i.succ) {j : α → Lab g n i.succ}
    {t : α → ℝ} (hj : Function.Injective j) (ht : ∀ k, t k ∈ Set.Icc 0 1)
    (hc : ∑ k, t k ≤ 1) :
    (∑ k, gap (p.raw ⊓ w.G.jet p.base i (j k) (t k)) p.bot) ≤
      gap (⨆ k, p.raw ⊓ w.G.jet p.base i (j k) (t k)) p.bot := by
  cases isEmpty_or_nonempty α
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact gap_nonneg ..
  obtain ⟨u, htu, hu1, hu⟩ := pad (fun k => (ht k).1) hc

  let G k := p.raw ⊓ w.G.jet p.base i (j k) (u k)
  have he : (⨆ k, G k) = p.raw := by
    apply eq_of_le_of_rk_ge (iSup_le fun _ => inf_le_left)
    refine le_trans ?_ (shrink_rank (hp.world.valid.jets_direct p.base i _ _ hj hu hu1.le)
      (fun _ => inf_le_right))
    simp only [G, hp.raw_even.jet_rank hp.world _ (hu _), ← Finset.mul_sum, hu1, mul_one,
      le_refl]
  refine shrink (g := G) ?_ (fun k => inf_le_inf le_rfl
    (hp.world.valid.jet_mono _ _ _ (ht k) (hu k) (htu k)))
  rw [he]
  simp only [G, hp.jet_gap _ (hu _), ← Finset.mul_sum, hu1, mul_one]
  exact p.width_eq.le

variable {a : Ax g} {z : Zoom g n a}
variable (hp : p.OK w a) (hz : z.OK w.c)
variable {s : α → Stamp g n a} (hs : ∀ k, (s k).OK)
  (hc : (∑ k, (z.shape (s k)).charge n a) ≤ 1)
variable {j : α × Θ n → Lab g n a} (hj : Function.Injective j)
  (he : ∀ r, (j r).1 = r.2)

include hp hz hs hc hj he

lemma pieces_capacity :
    (∑ r, gap (p.piece w (j r) (z.shape (s r.1))) p.bot) ≤
      gap (⨆ r, p.piece w (j r) (z.shape (s r.1))) p.bot := by
  cases a using Fin.cases
  · have hb : p.bot = ⊥ := by rw [hp.init rfl]; rfl
    simp only [hb, gap, inf_bot_eq, rk_bot, sub_zero]
    exact (hp.world.valid.rects_direct _ _ _ _
      (fun k => hz.rect (hs k)) hc hj he).symm.le
  · rename_i i
    simp only [piece, Fin.cases_succ, Zoom.shape_height]
    refine jets_capacity (j := j) hp (t := fun r => z.y (s r.1).height) hj
      (fun r => hz.y_mem (hs r.1).top) ?_
    refine le_trans (le_of_eq ?_) hc
    simp [Fintype.sum_prod_type, Θ, Shape.charge]

/-- Tightness of a stamp family. -/
lemma capacity : p.Tight w z (⋃ r, (s r.1).dots (j r)) := by
  let D r := (s r.1).dots (j r)
  let P r := p.piece w (j r) (z.shape (s r.1))
  apply (p.tight_iff w z (down_iUnion fun r => Stamp.down ..)).mpr
  calc
    p.width * z.unit * (⋃ r, D r).ncard
      ≤ p.width * z.unit * ∑ r, ((D r).ncard : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_pos hp.pos hz.unit_pos).le
        exact_mod_cast Set.ncard_iUnion_le_of_fintype D
    _ = ∑ r, gap (P r) p.bot := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold P D
      rw [hp.piece_gap hz (hs _), z.area (hs _), Stamp.card_dots, mul_assoc]
    _ ≤ gap (⨆ r, P r) p.bot := hp.pieces_capacity hz hs hc hj he
    _ ≤ rk (p.acc w z (⋃ r, D r)) - rk p.bot := by
      rw [gap_eq]
      refine sub_le_sub (rk_mono (sup_le (iSup_le fun r => ?_) (p.bot_le_acc w z))) le_rfl
      refine le_trans ?_ (p.acc_mono w z (Set.subset_iUnion D r))
      unfold D
      rw [hp.acc_stamp hz (hs _)]
      exact le_sup_right

end OK
end OAI.NumberTheory.Langlands.Search.Tile.Tube
