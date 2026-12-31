module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Capsule
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Offer

/-!
# Arithmetic measurement on a stack

A measurement à la Pressure & Duration.
Actual mixed rectangle is tensor of block rectangles in the arithmetic system.
Any bracketing tree for tensor over blocks.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

/-- Shape of tensor assembly for a mixed word. Used over the stack of all blocks. -/
abbrev Piece.Tree (w : Piece l) := Duration.Tree (Finset.univ : Finset w.B)

namespace Trial

variable (a : Trial w) (t : w.Tree)

/-- Price durations, can be set separately for each chip. -/
abbrev Times := w.B → a.I → Badge → ℝ

/-- The usual comfortable duration criterion. -/
def Long (τ : a.Times) : Prop :=
  ∀ b, Duration.Long (a.r b) (w.badges b) a.W (τ b)

abbrev common (T : a.I → ℝ) : a.Times := fun _ i _ => T i

omit [HaveSys] in
lemma long_eventually : ∀ᶠ T in atTop, a.Long (a.common T) := by
  have h (b) (k : (w.badges b)) := eventually_ge_atTop
    (fun i => ((a.r b).micro i k).peak * a.W i)
  filter_upwards [eventually_all.mpr fun b => eventually_all.mpr (h b)]
    with T ht b i k hk
  exact ht b ⟨k, hk⟩ i

variable (τ : a.Times)

abbrev block (i : a.I) (x : a.Pose i) (b : w.B) : Room f p (a.partLab R i b) :=
  rectangle f (a.r b) (w.badges b) (τ b) i (x b)

def rect (i : a.I) (x : a.Pose i) : Room f p (a.lab R i) :=
  fold (reg f) (a.block f τ i x) t

/-- The finite-array offer determined by the actual arithmetic rectangles. -/
def offer (c : Price a.Pose) (xs : Sample a.Pose) (i : a.I) : Room f p (a.lab R i) :=
  choosePile 0 (xs i) (a.rect f t τ i) fun x => c ⟨i, x⟩

abbrev eval (c : Price a.Pose) (xs : Sample a.Pose) (i : a.I) :=
  (B.prime p).sections.rep (a.offer f t τ c xs i)

abbrev gears (w : Piece l) (b : w.B) := f.gears ((w.key b).setup S).chassis

abbrev scale := a.unit (gears f w)

/-- Arithmetic length meter. Includes the gap readout used in the pressure inequalities. -/
def assay : Assay a.Pose (B.prime p).Eval where
  prob := (B.prime p).law
  tier := a.tier
  mass := a.mass
  unit := a.scale f
  total c xs i e := gap (a.eval f t τ c xs i e) 0 / a.scale f i
  gap c d u xs i e :=
    gap (shift (a.eval f t τ c xs i e) (-u)) (a.eval f t τ d xs i e) / a.scale f i
  W := a.W

lemma rect_bound (i x) : IsScalarBound 0 (a.rect f t τ i x) :=
  fold_bound _ _ (fun _ => rectangle_bound ..) _

lemma offer_bound (c xs i) : IsScalarBound 0 (a.offer f t τ c xs i) :=
  choosePile_bound _ (a.rect_bound f t τ i) ..

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
