module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks
public import OAI.NumberTheory.Langlands.WeightMonodromy.SlotBlock
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Frame

import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.View.Lane
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# Sparse slot lanes in a chamber

A line tracking a sparse high mesh gives a lane at its slot layout,
hence fits with explicit accuracy controlled by contacts.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks

open Restr Incidence Sight

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable {A G ι : Type} [Fintype ι]
variable {Ω : Type} {P : Panel Ω C D}
variable {X S : GradeSys} {H : ℝ} {M : Signals Ω X}
variable {L : Lens X S G H} {B : Shares}
variable {p : PlaceDiagram C A G} {z : Station A} {Q : Meshed G ι}
variable {n : ℝ} {phase : PhaseData G}

variable {m : Line G H B} {e : B ≃ Q.Vert} (h : Tracks H Q m e)
variable (R : Plate P M L p z.x) (hz : z.H = H) (hz₀ : z.hub = 0)
variable {l : ℝ} {w : PosReal}
variable (hpack : p.Packs n z Q phase l (l + w))
variable (hlen : len C (p.slab z.x l (l + w)) = n * w * H)

include h R hz hz₀ hpack hlen

theorem lane :
    (R.view l w).Lane m ((p.slotLayout z Q l (l + w)).map e.symm) := by
  let T := p.slotLayout z Q l (l + w)
  have block (j) : (T.split.map e.symm).block j = T.split.block (e j) := by
    have hs : e.symm ⁻¹' {j} = {e j} := Set.ext fun _ => e.symm_apply_eq
    rw [Split.block_map, hs]
    rfl
  have image (j) :
      (T.map e.symm).pack.push ((T.map e.symm).split.block j) =
        ((p.slotEmit z Q (e j)).seg l (l+w)).range := by
    change T.pack.push ((T.split.map e.symm).block j) = _
    rw [block]
    exact p.slot_push_block ..
  have weight j : n * (l + w - l) * Q.highMass z.H (e j) =
      len C (p.slab z.x l (l + w)) * B.wt j := by
    rw [hz, h.mass, hlen, add_sub_cancel_left, mul_assoc (n * (w : ℝ))]
  refine ⟨⟨p.slotPack .., rfl⟩, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · change rk ((T.split.map e.symm).block j) = _
    rw [block]
    exact (hpack.slot_block_len _).trans (weight j)
  · rw [image]
    exact ((len C).rk_monic (hpack.slot_mono _)).trans ((hpack.slot_len _).trans (weight j))
  · rw [image, P.exactJ.sub_range, R.spot, PlaceDiagram.slotEmit]
    unfold PlaceDiagram.slotJet
    rw [hz₀, h.order, h.band, hz]

theorem fit (hn : 0 < n) (hH : 0 < H) {b} (hb : phase.ContactLE Q.S b) :
    L.Fit m w (100 * Q.highOrd H * b * Real.exp Q.I.hi / w) := by
  have hw : 0 < (w : ℝ) := w.2
  apply (h.lane R hz hz₀ hpack hlen).fit (by rw [hlen]; positivity)
  rw [Layout.defect_map]
  apply (hpack.slot_defect hb).trans
  rw [hlen, hz]
  apply le_of_eq
  field_simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Tracks
