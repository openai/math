module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Word
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Bank.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.GlobeDefs

/-!
# A mixed-slot word

Mixed-slot variant for force:tail. Builds on the Pressure formulation;
the particular arithmetic measurement program matters.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

/-- Dimensions and names (part of a `FieldSetup`).
The key's auxiliary dimensions may vary; the auxiliary cap is inherited
from the common setup (the key's own cap is ignored). -/
structure Key where
  Leg : Type
  [legs : Fintype Leg]
  [dec : DecidableEq Leg]
  aux : PanelData

attribute [instance] Key.legs Key.dec

abbrev Key.setup (k : Key) (S : FieldSetup F) : FieldSetup F :=
  { S with
    Leg := k.Leg, legs := k.legs, legDec := k.dec,
    aux := { k.aux with auxCap := S.aux.auxCap } }

abbrev Key.scope (k : Key) (l : S.Scope p) : (k.setup S).Scope p := { l with }

/-- One or several blocks. Within each block use an ordinary Pressure program
(with the option of crossing orders); blocks can have different shapes.
Block programs share arithmetic system, donor, field data. -/
structure Piece (l : S.Scope p) where
  B : Type
  [finite : Fintype B]
  [dec : DecidableEq B]
  [nonempty : Nonempty B]
  key : B → Key
  word (b : B) : Word ((key b).scope l)
  globe : l.Globe (Σ b, ↥(word b).a.slots)

attribute [instance] Piece.finite Piece.dec Piece.nonempty

namespace Piece

variable (w : Piece l)

abbrev badges (b : w.B) := (w.word b).a
abbrev Slots (b : w.B) := ↥(w.badges b).slots
abbrev Slot := Σ b, w.Slots b

end Piece

/-- Arbitrary valid microscopic limit along an ultrafilter.
A viewport W grown by choice; durations handled separately.
Bank convention for anchors can be set blockwise. -/
structure Trial (w : Piece l) where
  I : Type
  U : UFrame I
  run (b : w.B) : Run I (w.word b)
  valid (b) : (run b).Valid U.f
  W : I → ℝ
  positive (i) : 0 < W i
  grows : Tendsto W U.f atTop
  bank : w.B → Bank

namespace Trial

variable {w : Piece l} (a : Trial w)

abbrev r (b : w.B) := (a.run b).station

lemma valid_r (b) : (a.r b).Valid a.U (w.badges b) :=
  (a.valid b).station

lemma ci : a.U.CI := (a.valid (Classical.ofNonempty)).ci

abbrev Part (b : w.B) (i : a.I) := (a.r b).poses (w.badges b) i
abbrev Pose (i : a.I) := ∀ b, a.Part b i

/-- Exhaustion tiers for the poses. -/
def tierAt (bank : w.B → Bank) (n : ℕ) : Set (Σ i, a.Pose i) :=
  {x | ∀ b, ⟨x.1, x.2 b⟩ ∈ (bank b).tier (a.r b) (w.badges b) n}

lemma tierAt_mono (bank) : Monotone (a.tierAt bank) :=
  fun _ _ le _ hx b => (bank b).tier_mono _ _ le (hx b)

abbrev tier := a.tierAt a.bank

def mass (i : a.I) : ℝ :=
  ∏ b, ((a.r b).mass (w.badges b) i * ((a.r b).s i).weight (w.badges b))

def unit (q : w.B → Gears) (i : a.I) : ℝ :=
  ∏ b, (a.r b).unit (q b) (w.badges b) i

lemma mass_pos (i) : 0 < a.mass i :=
  Finset.prod_pos fun b _ => mul_pos ((a.r b).mass_pos ..) (Schedule.weight_pos ..)

lemma unit_pos (q) (i) : 0 < a.unit q i :=
  Finset.prod_pos fun b _ => (a.r b).unit_pos ..

/-- There are valid simultaneous trials. -/
lemma nonempty (w : Piece l) : Nonempty (Trial w) := by
  choose r h using fun b => (w.word b).running
  let U : UFrame ℕ := ⟨.of atTop⟩
  have le : U.f ≤ atTop := Ultrafilter.of_le _
  have g : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  exact ⟨⟨_, U, r, fun b => (h b).mono le, _, fun _ => by positivity,
    g.mono_left le, fun _ => .joint⟩⟩

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
