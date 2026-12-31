module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Launch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Lens
public import OAI.NumberTheory.Langlands.Lifts

import OAI.NumberTheory.Langlands.WeightMonodromy.SlotBlock
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic

/-!
# Tracking a sparse high mesh by a line of markers

Slot indices can be reindexed, allowing a common index system
across all translates of one mesh (or even of many meshes of the
same shape).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Langlands

open Sight Incidence

variable {G ι : Type} {B : Shares}

/-- A line tracks a high mesh. -/
structure Tracks (H : ℝ) (Q : Meshed G ι) (m : Line G H B) (e : B ≃ Q.Vert) : Prop where
  label (j) : (m.mark j).label = Q.label (e j)
  left (j) : (m.mark j).left = (Q.seg (e j)).lo
  right (j) : (m.mark j).right = (Q.seg (e j)).hi
  order (j) : (m.mark j).order = Q.highOrd H
  mass (j) : Q.highMass H (e j) = H * B.wt j

variable {H : ℝ} {Q : Meshed G ι} {m : Line G H B} {e : B ≃ Q.Vert}

theorem Tracks.band (h : Tracks H Q m e) (j) :
    (m.mark j).band = Q.slotBand (e j) := by
  rw [Marker.band, h.label, h.left, h.right]
  rfl

theorem Tracks.label_mem (h : Tracks H Q m e) (j) : (m.mark j).label ∈ Q.S := by
  rw [h.label]
  exact (e j).2.2

/-- Line with prescribed indexing and weights. -/
theorem exists_tracks [Finite G]
    (hH : 0 < H) (hg : Q.Good) (hf : Q.Fine (1 / 10))
    (e : B ≃ Q.Vert) (hm : ∀ j, Q.highMass H (e j) = H * B.wt j) :
    ∃ m, Tracks H Q m e := by
  let mark (j) : Marker G := ⟨Q.label (e j), (Q.seg (e j)).lo, (Q.seg (e j)).hi,
    Q.highOrd H, hg.seg_pos _, hf _, hg.highOrd_pos hH⟩
  have sh (j) : (mark j).share H = B.wt j := by
    have hm' : (mark j).mass = Q.highMass H (e j) := (hg.highMass_marker ..).symm
    rw [Marker.share, hm', hm, mul_div_cancel_left₀ _ hH.ne']
  exact ⟨⟨mark, sh⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, hm⟩

variable {S : Finset G} {len y : ℝ} {n : ℕ}

/-- Uniform shares for equal-cell mesh. -/
theorem exists_tracks_launch [Finite G] (hH : 0 < H) (N : ℕ+) (hN : N.val = n * S.card)
    (hg : (launch S len y n).Good) (hf : (launch S len y n).Fine (1 / 10)) :
    ∃ (m : Line G H (Shares.uniform N)), ∃ e, Tracks H (launch S len y n) m e := by
  let e : Shares.uniform N ≃ (launch S len y n).Vert :=
    Fintype.equivOfCardEq (by
      change Fintype.card (Fin N.val) = Fintype.card (Fin n × ↥S)
      simp [hN])
  have hl : 0 < len := by simpa only [span_launch] using hg.pos.span_pos
  have hm j : (launch S len y n).highMass H (e j) = H * (N.val : ℝ)⁻¹ := by
    rw [Meshed.highMass, Meshed.seg, span_launch, span_cell_launch]
    change H * (len / n / len) / S.card = _
    rw [div_right_comm, div_self hl.ne', hN, Nat.cast_mul, mul_inv]
    ring
  obtain ⟨m, h⟩ := exists_tracks hH hg hf e hm
  exact ⟨m, _, h⟩

/-- Shifted line tracks the translated mesh. -/
theorem Tracks.shift_launch [Group G] {e} (h : Tracks H (launch S len y n) m e)
    (a : ℝ) (g : G) :
    ∃ e', Tracks H (launch (S.leftMul g) len (y + a) n) (m.shift a g) e' := by
  let Q := launch S len y n
  let Q' := launch (S.leftMul g) len (y + a) n
  have hc : Q'.S.card = Q.S.card := Finset.card_leftMul ..
  let e' : B ≃ Q'.Vert :=
    e.trans (Equiv.prodCongr (Equiv.refl _) (S.equivLeftMul g))
  have hs (j) : (Q.seg (e j)).shift (-a) = Q'.seg (e' j) := by
    rw [show -a = y - (y + a) by abel]
    exact shift_cell_launch ..
  refine ⟨e', ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact congrArg (g * ·) (h.label j)
  · intro j
    change (m.mark j).left - a = (Q'.seg (e' j)).lo
    rw [← hs, h.left, sub_eq_add_neg]
    rfl
  · intro j
    change (m.mark j).right - a = (Q'.seg (e' j)).hi
    rw [← hs, h.right, sub_eq_add_neg]
    rfl
  · intro j
    apply (h.order j).trans
    unfold Side.highOrd Side.horiz Side.density
    rw [span_launch, span_launch, hc]
  · intro j
    suffices Q'.highMass H (e' j) = Q.highMass H (e j) from this.trans (h.mass j)
    rw [Meshed.highMass, Meshed.highMass, ← hs, Seg.span_shift, hc]
    simp only [Q, Q', span_launch]

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
