module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Radiator
public import OAI.NumberTheory.RankCircuits.Harp.Balance
public import OAI.NumberTheory.RankCircuits.Rocket.Fuse

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open Arena Dynamo Harp Hearth ScaleSeq
variable
  (z : Archive) [z.Ukulele] [z.PitchEngine] [z.Printer] [z.Weld]

private theorem price_fire {f : Fuel} (ok : f.OK) {X}
    (eq : X = (z.harp.dense (f.mock z.E)).prox .unary (fun _ => z.seed)) :
    z.harp.fire f X ≤ z.harp.dense (f.mock z.E) X + 1 := by
  suffices z.harp.fire f X ≤ₐ[gS.v] z.harp.dense (f.mock z.E) X by rtrop
  have e (r t) (h : f.Has r t) :
      z.harp.dense (ign z.E r t) X ≤ₐ[gS.v] z.harp.dense (proxy z.E r t) X := by
    rw [eq]
    exact ((z.paysRow_mock ok h).stage z.venue_seed_base .unary).recital.proxy_dominates
  cases f using Fuel.cases with
  | one r t => rw [Fuel.mock,Fuel.total_one,Instrument.fire_one]; exact e _ _ (by simp)
  | pair r t s u =>
    rw [Fuel.mock,Fuel.total_pair,Instrument.fire_pair]
    have l := e r t (by simp)
    have k := e s u (by simp)
    unfold Instrument.dense at *
    rw [Instrument.band_add, Loss.add_apply,Loss.add_apply]
    rtrop only [l,k]

theorem injector : z.harp.Injector z.seed := by
  intro f ok
  let M := z.volume (f.mock z.E)
  obtain ⟨Y,eq⟩ : ∃ Y, Y = (M 0).prox .unary (fun _ => z.seed) := ⟨_,rfl⟩
  have cheap : z.harp.fire f Y ≤ M 0 Y + 1 := z.price_fire ok eq
  obtain ⟨b,hb,c,p⟩ := (z.broadcast_mock ok).radiate z.venue_seed .unary eq one_pos
  rw [show topS.res (1:gS.R).val = 1 by simp] at c p
  change M b Y ≤ M 0 Y + 1 at c
  change (M 0).optimum _ _ ≤ (M b).optimum _ _ + 1 at p
  rw [Loss.optimum,← eq, fid_diag] at p
  have gap (Z) := (M b).optimum_le .unary (fun _ => z.seed) Z
  simp only [fid_diag] at gap
  refine ⟨b,hb,Y,Instrument.repulsor z.seed Y (M b) (fun Z => by cash [gap Z])
    (r:=z.harp.fire f Y) (by cash [gap Y])⟩

end Archive
end OAI.NumberTheory.RankCircuits
