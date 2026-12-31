module

public import OAI.NumberTheory.Langlands.Search.Tile.Roster
public import OAI.NumberTheory.Langlands.Search.Tile.Menu
public import OAI.NumberTheory.Langlands.Search.Tile.Layer

/-!
# Cost of refinement on a fiber

For fixed rig, compare the sum of child densities on a central prefix
to a quote. The forward accumulations are bracketed by

* markers through the winning block;
* the same markers, plus the prefix at the winning label and all
  initially tested-height squares there.

The latter extras cost only their area.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

variable {g n k : ℕ} {a : Ax g} {L : Type} [CompleteLattice L]
  [Ranked L] [CutOK L]

abbrev early (g n : ℕ) (a : Ax g) : Stamp g n a := Stamp.row (chunk g n)

lemma early_ok (g n) (a : Ax g) : (early g n a).OK := Stamp.row_ok (chunk_le ..)

lemma early_card (g n) (a : Ax g) :
    (early g n a).squares.ncard = cols g n a * chunk g n := by
  rw [Stamp.card_squares _ (early_ok ..)]
  simp [early, Stamp.row]

variable {w : World g n L} {p : Tube g n L} (hp : p.OK w a)

namespace Panel.OK
variable {P : Panel g n k a} {z : Zoom g n a} {r : Rig g n k a}
variable (hz : z.OK w.c) (h : P.OK z) (hr : r.OK)
include hp hz h hr

lemma bounds (d : Menu n) (u : Square g n a)
    (hc : Central d.1 u) (hm : u ∈ (d.stamp a).squares) :
    let S := P.through r.paint (r.block.val + 1)
    let E := S ∪ (d.stamp a).dots r.win ∪ (early g n a).dots r.win
    let q := (r.win,u)
    let child := p.forward w z ((P.program r).before d.1 q) q
    p.acc w z S ≤ child.bot ∧ child.top ≤ p.acc w z E := by
  dsimp only
  rw [Tube.forward_bot, hp.forward_top hz ((P.program_ok hr).ready d.1 (P.mk_all r u)),
    h.before_central hr hc]
  refine ⟨p.acc_mono w z Set.subset_union_left, p.acc_mono w z ?_⟩
  refine Set.insert_subset (Or.inl (Or.inr ⟨rfl,hm⟩)) (Set.union_subset
    (Set.subset_union_left.trans Set.subset_union_left) ?_)
  rintro v ⟨he,hs⟩
  rcases serial_le_cases hs.le hc with hi | ⟨cv,hle⟩
  · exact Or.inr ⟨he,Stamp.mem_row.mpr hi⟩
  · exact Or.inl (Or.inr ⟨he, (d.mem ..).mpr ⟨cv.2,
      lt_of_le_of_lt (Fin.le_def.mp hle) ((d.mem ..).mp hm).2⟩⟩)

end Panel.OK

namespace Kit
variable (K : Kit g n k a) (r : Rig g n k a)

open Function

omit [Ranked L] [CutOK L] in
def branch (b : Bin n) (x : Cell g n) (w : World g n L) (p : Tube g n L)
    (u : Square g n a) : Tube g n L :=
  K.child r b (update x a u) w p r.win

omit [Ranked L] [CutOK L] in
lemma branch_live (b) (x) (u : Square g n a) (hl : Live a b (update x a u)) :
    K.branch r b x w p u =
      p.forward w K.zoom (((K.sheet b x).program r).before b (r.win,u)) (r.win,u) := by
  rw [branch, K.child_live _ _ _ hl, update_self,
    K.sheet_congr (b' := b) ⟨fun _ => rfl, Agree.update _ _⟩]


namespace OK
variable {K r} (h : K.OK w.c) (hr : r.OK)
include hp h hr

lemma branch_apart (b x u v) (hne : u ≠ v) :
    (K.branch r b x w p u).Apart (K.branch r b x w p v) :=
  h.apart hp hr (K.has_win ..) (K.has_win ..)
    ((Agree.update _ _).trans (Agree.update _ _).symm)
    (by rw [update_self, update_self]; exact fun he => hne (congrArg Prod.snd he))

lemma fiber (J : Meter L) (d : Menu n) (x : Cell g n) (s)
    (hc : d.Cover a s) (hl : ∀ u ∈ s, Live a d.1 (update x a u))
    (R : Roster k) (run : R.Runs K.zoom (K.sheet d.1 x)) :
    ∑ u ∈ s, J.density (K.branch r d.1 x w p u) ≤
      s.card * p.ask w J (R.front p w r.paint (r.block.val+1)) r.win
          (K.zoom.shape (d.stamp a)) +
        3 * Fintype.card (Square g n a) / B n := by
  let P := K.sheet d.1 x
  let S := P.through r.paint (r.block.val+1)
  let V := S ∪ (d.stamp a).dots r.win
  let E := V ∪ (early g n a).dots r.win
  let z := K.zoom
  let c := K.branch r d.1 x w p
  have bounds u (hu : u ∈ s) : p.acc w z S ≤ (c u).bot ∧ (c u).top ≤ p.acc w z E := by
    dsimp only [c]
    rw [K.branch_live _ _ _ _ (hl u hu)]
    exact (h.sheet ..).bounds hp h.zoom hr d u (hc.center u hu) (hc.mem u hu)

  have eq (u) : J.density (c u) * z.unit =
      p.value J (c u).top - p.value J (c u).bot := by
    have width : (c u).width = p.width * z.unit :=
      (h.step hp hr (K.has_win ..)).size
    rw [Tube.value, Tube.value, ← sub_div, eq_div_iff hp.pos.ne',
      mul_assoc, mul_comm z.unit, ← width, J.density_mul, Meter.gain]
  have ss : (∑ u ∈ s, J.density (c u)) * z.unit ≤ p.credit w J z E - p.credit w J z S := by
    simp_rw [Finset.sum_mul, eq]
    refine sum_width _ _ (p.value_mono J (p.acc_mono w z (Set.subset_union_left.trans
      Set.subset_union_left))) (fun _ hu => p.value_mono J (bounds _ hu).1)
      (fun _ hu => p.value_mono J (bounds _ hu).2) ?_
    exact fun _ _ _ _ he => (h.branch_apart hp hr d.1 x _ _ he).imp
      (fun h => p.value_mono J h) (fun h => p.value_mono J h)
  rw [run.front hp h.zoom (h.sheet ..)]
  let q := p.ask w J (p.acc w z S) r.win (z.shape (d.stamp a))
  let C : ℝ := cols g n a * (chunk g n : ℝ)
  have zz : 0 < z.unit := h.zoom.unit_pos
  have hj : (d.stamp a).squares.ncard * q ≤ s.card * q + 2*C :=
    calc
      _ ≤ (s.card + 2*C) * q :=
        mul_le_mul_of_nonneg_right (by unfold C; exact_mod_cast hc.card) (p.ask_nonneg ..)
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_of_le_one_right (by unfold C; positivity)
          (p.ask_le ..))

  have c₁ : p.credit w J z V - p.credit w J z S ≤ z.unit * (s.card*q + 2*C) := by
    rw [hp.credit_add J h.zoom (d.ok a) r.win S, z.area (d.ok a), mul_assoc]
    exact mul_le_mul_of_nonneg_left hj zz.le
  have c₂ : p.credit w J z E - p.credit w J z V ≤ z.unit * C := by
    rw [hp.credit_add J h.zoom (early_ok ..) r.win V, z.area (early_ok ..),
      early_card, Nat.cast_mul]
    exact mul_le_of_le_one_right (by positivity) (p.ask_le ..)
  rw [mul_div_assoc 3, ← cols_chunk]
  apply le_of_mul_le_mul_right _ zz
  linear_combination ss + c₁ + c₂

end OK
end Kit
end OAI.NumberTheory.Langlands.Search.Tile
