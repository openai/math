module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Strike

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Curtain
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Moon
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.KImage
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Ascend
import OAI.NumberTheory.Langlands.LatticeModifications.FilmCollect

/-! Bill assembly. -/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

variable [Serre.Available.{0}]

public theorem ringStrikeProof : Strike where
  assembly := by
    intro I B p U ci d A _ μ b j ok a x live view Ω
    let : (wheel U p).U.CI := ci
    have v := live.flat.valid
    obtain ⟨w⟩ := live.receipt Ω j
    have h := collectsFilms (d.climb v) x.prism.film μ b view Ω _ ok
    rw [show (fun m => μ m * d.W * b.B j) = fun m => max d.W 0 * (μ m * b.B j) from
      funext fun _ => by rw [max_eq_left v.pos.le, ← mul_assoc, mul_comm (μ _) d.W]]
    refine reflectAssembly (moon_scales d) (V' := x.sourceD) (X' := x.targetD Ω j)
      (d.stock.liftIso w.iso) (d.stock.liftIso w.beam) ?_ ?_ (h d.W)
    · intro m
      apply d.stock.incl_faithful
      rw [AF.map_seq, AF.map_seq]
      exact w.square m
    · intro m
      apply d.stock.incl_faithful.sub_injective
      change d.ι.sub _ = d.ι.sub ((moon d).sub _)
      rw [d.exact.sub_push, moon_sub]
      exact w.toSeal.image live j m

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
