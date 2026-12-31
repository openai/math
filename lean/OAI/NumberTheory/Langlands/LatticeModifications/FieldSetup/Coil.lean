module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.After
public import OAI.NumberTheory.Langlands.Fr.Degree

/-!
# Scalar trajectories sharing a common shutter

All scalars obtained via a normalized Lang solution. A single-jump coil
expands at `r` by `1/z`, compensated at the fixed shutter by `β`. It has
mean log degree `r - shutter`. This description applies even though
clocks can be moved arbitrarily and need not occupy one period together.

This is what enables us to use fixed truncations of **clock** ranges in
folded presentations, yet express the actual exposures exactly (up to
rational change) over much longer unfolded times.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil

variable (p : Nat.Primes)
local notation "R" => FrameC p

abbrev pTag : StringTag p := Tag.residual p _
def beta : StringTag p := Tag.standard p (Tilt.pFlat p)
  (by rw [Tilt.norm_pFlat]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt))

def turn (k : ℤ) : R ≃+* R := (Witt.Frame.frob : R ≃+* R) ^ k

lemma turn_add (i j : ℤ) (x : R) :
    turn p (i+j) x = turn p i (turn p j x) := by
  unfold turn; rw [zpow_add]; rfl

lemma turn_zero (x : R) : turn p 0 x = x := by
  unfold turn; rw [zpow_zero]; rfl

lemma turn_one : turn p 1 = Witt.Frame.frob := zpow_one _

def ft (k : ℤ) : Rˣ →* Rˣ := Units.map (turn p k).toMonoidHom

def twist (k : ℤ) {ι : Type} [Fintype ι] [DecidableEq ι] :
    Fr p ι →* Fr p ι :=
  Matrix.GeneralLinearGroup.map (turn p k).toRingHom

variable {p}

/-- Normalized Lang equation for a tag. -/
structure Normal (z L : Rˣ) : Prop where
  lang : L = ft p 1 L * ((pTag p).z / z)
  red : Witt.Frame.red _ _ L.val = 1

open Classical in
def tail (z : Rˣ) : Rˣ :=
  if h : ∃ L, Normal z L then h.choose else 1

def load (z : Rˣ) (n : ℤ) : Rˣ :=
  (pTag p).z ^ n * ft p n (tail z)

/-- A coil with one compensated jump. -/
def single (z : Rˣ) (r u : ℝ) : Rˣ :=
  load z (after p r u) / load (beta p).z (after p shutter u)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def extra (d : S.Dial) (i : S.clock.Panel) (z : Rˣ) (u : ℝ) : Rˣ :=
  single z (d.extra i) u ^ d.power i

def leg (d : S.Dial) (i : S.Leg) (z : Rˣ) (u : ℝ) : Rˣ :=
  single z (d.t₂ i) u * single z (d.t₃ i) u * extra d (.inl i) z u

/-- Total scalar correction in the main summand. -/
def main (d : S.Dial) (z : S.clock.Panel → Rˣ) (u : ℝ) : Rˣ :=
  ∏ i, leg d i (z (.inl i)) u

/-- Total scalar correction on an auxiliary summand. -/
def aux (d : S.Dial) (z : S.clock.Panel → Rˣ) (i : S.clock.Aux) (u : ℝ) : Rˣ :=
  single (z (.inr i)) (d.a₂ i) u * extra d (.inr i) (z (.inr i)) u

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
