module
-- OAI.NumberTheory.EllipticRank: new trial order, moved drift, trim to whisper.

public import OAI.NumberTheory.RankCircuits.Ramp.Listen
public import OAI.NumberTheory.RankCircuits.Ramp.Whisper

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf
open scoped Rack
set_option synthInstance.maxSize 4096

open Hearth

variable {E : EC.Env}

/-- Effect of an inset on the read permutation. -/
@[internal] def insetRead (o : ReadPerm E) (r : Row) (c : Col) (z : GridM E) : ReadPerm E :=
  advance (inset r c z) * o

theorem letter_insetRead (o : ReadPerm E) (r : Row) (c : Col) (z : GridM E)
    {s : Row} (h : s ≠ r) (p) :
    letter E (letters (insetRead o r c z p)) s = letter E (letters (o p)) s := by
  standardize with h; exact Rack.letter_single_other _ _ _ _ _ _ h

theorem passive_insetRead (o : ReadPerm E) (r : Row) (c : Col) (z : GridM E)
    {f : Fuel} (h : f.Uses r) :
    passive (insetRead o r c z) f = passive o f := by
  apply arr_ext; intro p
  suffices ∀ s, letter E (passive (insetRead o r c z) f p) s = letter E (passive o f p) s by
    standardize with this; exact funext this
  intro s
  rw [passive_val,passive_val]
  split
  · rfl
  next g => exact letter_insetRead _ _ _ _ (by rintro rfl; exact g h) p

open HChannel

/-- Inset at an active row: under a size condition, new and old
trial channels at each leaf are TV-close up to relabeling. -/
theorem whisper_leaf (a : Schema E) (b : Tile) (o : ReadPerm E)
    {f : Fuel} (ok : f.OK) {r t} (hf : f.Has r t)
    (c : Col) (z : GridM E)
    (small : hushS.Mod (drift a r z ^ 2 * price E r t c)) (n : ℕˢ) :
    Relates hushS (trialKeys a f b o n) (trialKeys a f b (insetRead o r c z) n) := by
  have one : Relates hushS
      (prod (beaconKeys (frame b) o n) (listenKeys a o r t n))
      (prod (beaconKeys (frame b) (insetRead o r c z) n)
        (listenKeys a (insetRead o r c z) r t n)) := by
    rw [beaconKeys_val,beaconKeys_val,listenKeys_val,listenKeys_val, ← pull_prod, ← pull_prod]
    refine (whisper E r _ _ (frame_mild _) (ok.cap hf) _ (by trop [stamp_bounds n])
      (by trop [stamp_bounds n]) c z small).precomp _ _ (fun _ => by standardize; rfl)
  simp only [trialKeys,jointKeys_val,passive_insetRead _ _ _ _ hf.uses]
  refine (assoc ..).trans ((Relates.insertBefore ?_ _).trans (assoc ..).symm)
  cases f using Fuel.cases with
  | one i u =>
    rw [Fuel.has_one] at hf; rcases hf with ⟨rfl,rfl⟩
    simpa only [active_one]
  | pair i u j v =>
    simp only [active_pair,jointKeys_val]
    rw [Fuel.has_pair] at hf; rw [Fuel.ok_pair] at ok
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [listen_identical _ j (letter_insetRead o r c z ok.1.symm)]
      exact one.attach _
    · rw [listen_identical _ i (letter_insetRead o r c z ok.1)]
      exact one.insertBefore _

end OAI.NumberTheory.RankCircuits.Ramp
