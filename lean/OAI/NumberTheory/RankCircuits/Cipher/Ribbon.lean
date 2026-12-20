module
-- OAI.NumberTheory.EllipticRank changes: sparse. Veil now sends to a length-limited read; ray recoding matches in RMS.
public import OAI.NumberTheory.RankCircuits.Cipher.Decode
public import OAI.NumberTheory.RankCircuits.Veil.Cloak
public import OAI.NumberTheory.RankCircuits.Lantern.Still
public import OAI.NumberTheory.RankCircuits.Crystal.Wire
public import OAI.NumberTheory.RankCircuits.Lantern.Reecho
public import OAI.NumberTheory.EllipticRank.Oscillator.BaseBrief

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Cipher
open NSA Growth ScaleSeq Igneous Square Harp Leaf Hearth
open scoped Rack

@[internal] def StripObj (E : EC.Env) (A : Obj.{0}) : Obj :=
  ★[r := rack,u := job E](r.Strip u A)

abbrev Strip (E A) := (StripObj E A).El

namespace Strip

variable {E : EC.Env} {A : Obj.{0}} (S : Strip E A)

@[internal] def hide : IPred Bit := ★(S.hide)
@[internal] def sheet : Packet E ⟶ᵢ (Mask ⟶ᵢ A) := ★(S.sheet)
@[internal] def cell (i : Mask) : Packet E ⟶ᵢ A := opack fun p => S.sheet p i
@[internal] def shift (i : Mask) : Registry E := ★(S.shift i)
@[internal] def step : ℕˢ := ★(S.step)

@[internal] def Ready [HFinite A] [Nonempty A] : Prop :=
  S.step ∣ masterN E ∧ hUniform S.sheet ∧
  hIndep (partialCodon E S.hide) S.sheet

@[internal] def Reads (x : Packet E ⟶ᵢ A) (d : HPerm (Packet E)) : Prop :=
  ★(S.Reads x d)

/-- Veil operator. -/
@[internal] def mat (i : Mask) : ActorMat E := play (veil S.step (S.shift i))

def Paid (f : Fuel) : Prop :=
  S.step ∣ masterN E ∧ ∀ i p, S.shift i p ≠ 0 →
    ∃ t, f.Has (ifst p) t ∧ gS.Tiny ((S.step:ℝˢ)^2 * price E (ifst p) t (isnd p))

theorem varnish (i) : Varnish E (S.mat i) := varnish_veil ..

/-- Accompanying actor permutation for decoder d. -/
@[internal] def tail (d : HPerm (Packet E)) : HPerm (Actor E) :=
  ★((Equiv.refl _).prodCongr (Crystal.Deck.Wire.relay 1 d))

variable {S} {x : Packet E ⟶ᵢ A} {d : HPerm (Packet E)}

theorem tail_seen (a : Actor E) : seen (tail d a) = hitEar d (seen a) := by
  standardize
  exact congrArg (fun c => c.2) (Crystal.Deck.Wire.relay_obs ..)

theorem tail_tile (a : Actor E) : ifst (tail d a) = ifst a := by standardize; rfl

theorem Reads.partialCodon (h : S.Reads x d) (a) :
    partialCodon E S.hide (d a) = partialCodon E S.hide a := by
  standardize with h; exact h.1 _

open Tunnel Archive HX
variable {z : Archive} [z.Ukulele] [z.Printer] [z.Weld] [z.PrinterOK]
variable {S : Strip z.E A} {x : Packet z.E ⟶ᵢ A}
variable {d : HPerm (Packet z.E)}

theorem Reads.fixes (h : S.Reads x d) (k : Terse d) :
    (z.permActor (tail d) (z.shadowMT S.hide)).Near pressS (z.shadowMT S.hide) := by
  apply z.near_perm
  intro t r b
  simp only [shadowCast_apply, tail_tile, tile_satActor, tail_seen, seen_satActor]
  exact z.songbook.shadow S.hide t h.partialCodon (k.mono z.songbook.includes)

theorem Reads.decodes (h : S.Reads x d)
    (k : Terse d) (a : Terse A) (l : Terse S) (i) :
    (z.permActor (tail d) (z.driveActor (S.mat i) (z.ray x))).Near pressS
      (z.ray (S.cell i)) := by
  let y : Packet z.E ⟶ᵢ A := opack fun p => S.cell i (d p)
  have w : z.driveActor (S.mat i) (z.ray x) = z.ray y := by
    apply z.driveActor_enact (vivid_veil ..).audition
    intro a b m
    obtain ⟨η,s,rfl⟩ := veil_support m
    rw [rayCast_apply,rayCast_apply,seen_actorShift]
    apply z.penRay_eq (binned_advance _)
    standardize with s h
    intro u v
    change S.sheet (d (Rack.advance η u)) i = S.sheet (d (Rack.advance η v)) i ↔ _
    rw [h.2 i η s u,h.2 i η s v]
  rw [w]
  apply z.near_perm
  intro t r b
  simp only [rayCast_apply,tail_seen,seen_satActor]
  exact z.songbook.ray (show Sends d y (S.cell i) from by standardize; exact fun _ _ => Iff.rfl) (k.mono z.songbook.includes) (by brief) (by brief)

end Strip
end Cipher
end OAI.NumberTheory.RankCircuits
