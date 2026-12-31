module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.RelA.RelABasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic

/-!
# Slot layout blocks
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram

open Sparse Incidence

variable {C : Ac.{0}} [Abel C] {A G ι : Type} [Fintype ι]
variable (p : PlaceDiagram C A G) (z : Station A) (Q : Meshed G ι) (l t : ℝ)

theorem slot_push_block (i) :
    (p.slotLayout z Q l t).pack.push ((p.slotLayout z Q l t).split.block i) =
      ((p.slotEmit z Q i).seg l t).range := by
  change (p.slotPack ..).asRel.push ((bipro.split _).block i) = _
  rw [RelA.asRel_push, bipro.split_block, ← Mor.range_seq, slotPack, bipro.incl_desc]

variable {p z Q l t} [Measured C] {n : ℝ} {P : PhaseData G}

theorem Packs.slot_block_len (h : p.Packs n z Q P l t) (i) :
    (len C).sb ((p.slotLayout z Q l t).split.block i) =
      n * (t - l) * Q.highMass z.H i := by
  change (len C).sb ((bipro.split _).block i) = _
  rw [bipro.split_block, ← h.slot_len]
  exact (len C).rk_monic (bipro.incl_monic ..)

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed

theorem Good.highMass_marker {G ι : Type*} [Finite G] {Q : Meshed G ι}
    (h : Q.Good) (H : ℝ) (i : Q.Vert) :
    Q.highMass H i = Q.highOrd H * ((Q.seg i).span / Nat.card G) := by
  unfold highMass Side.highOrd Side.horiz Side.density
  field_simp [h.natCard_pos.ne', h.card_pos.ne', h.pos.span_pos.ne']

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Meshed
