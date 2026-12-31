module
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleLow
public import OAI.NumberTheory.Langlands.LatticeModifications.Linked
public import OAI.NumberTheory.Langlands.Imprint

/-!
# Contact coupon charges at a fixed positive pair

Prices for one duplicate-slot Chamber at a Season finish `T`. Yaw `ρ`
tends to 1 slowly from below, so `(1−ρ) T` tends to infinity.
Thus on the active band a price with exact aperture slope `j` and
intercept `j ρ T` (plus bounded readings) has strict localization
margin against the chord of the radial extrapolation. The displacement
endpoint aligns to an aperture slightly smaller than `j`, needed in
the fixed-slit argument.

Only masks inside a fixed ambient offset range are charged.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace Worth

abbrev Mask (S : FieldSetup F) := Jordan (Offset.Haar S.n F S.b)

def mass (Ω a : Mask S) : ℝ := (Offset.Haar S.n F S.b).real (Ω ⊓ a : Mask S)

def yaw (n : ℕ) : ℚ := n.sqrt / ((n.sqrt : ℚ) + 1)

open Classical in
def link (s : Spire l) (a : Mask S) (j t : ℝ) (x : s.Pair) : ℝ :=
  if ∃ g ∈ a, x.1.Link x.2 s.w t g then j*t else 0

end Worth

variable {s : Spire l}

def Airspace.depth (a : Airspace s) (n : ℕ) : ℝ := (a.season n).finish

namespace Eagle

open Worth


variable {Ω : Mask S} (e : Eagle s Ω)

open Classical in
/-- Coupon activation price: only near contact, with ambient offset mask. -/
def coupon (n : ℕ) (a : Mask S) (j : ℝ) (b : e.O.Fee) (x : s.Pair) : ℝ :=
  if e.holds n (Ω ⊓ a : Mask S) x then
    j*((yaw n : ℝ)*e.depth n -
      (e.season n).loss (e.single x.1) (e.single x.2)) + b (e.site n x)
  else 0

/-- Extraction on a physical pair. -/
def loc (side : Bool) (x : s.Pair) : e.P.O.S :=
  e.P.site _ (if side then x.2 else x.1)

/-- Physical root or satellite charge; measure costs in a chamber with
at most one of the two. -/
def toll (side : Bool) (b : e.P.O.Fee) : s.Pair → ℝ :=
  b ∘ e.loc side

/-- Routing of a fee to a peak fee. -/
def via (side : Bool) (b : e.P.O.Fee) : e.O.Fee :=
  b ∘ e.portal side

end Eagle

end OAI.NumberTheory.Langlands.LatticeModifications
