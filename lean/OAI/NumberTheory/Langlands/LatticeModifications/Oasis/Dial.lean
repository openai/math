module
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Horizon
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch

/-!
# Oasis dials

Clearance geometry for a horizontal mixed contact receipt campaign.
Low/high distinguish economics clearance (the peak bill) and eligibility
to buy a contact receipt with the pointwise/daylight certificate. Use the
same dial to go to nearby years. The geometry here is for **folded** clocks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Mandate Supply Anchor PIT Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

/-- A pair of slots, two hub names, a donor (with CM reference), a speed profile,
an aperture, a low and a high rate, palette compactum, and speed floor. -/
structure Dial (l : S.Scope p) (a : S.QuakeShape) where
  pair : Twin
  left : pair.fx
  right : pair.fy
  n : Cradle l a
  w : S.clock.Panel → ℝ
  j : ℚ
  lo : ℝ
  hi : ℝ
  K : Set S.clock.Color
  σ : ℝ

namespace Dial
variable (g : Dial l a)

abbrev b : Banner l a := ⟨g.pair.x, g.pair.y, g.n.ref, g.w, g.j⟩

abbrev site (t : Terrain l fun _ => a) : Site l (fun _ => a) :=
  ⟨⟨t.venue.quake g.pair.x, g.pair.x, g.pair.y, g.w⟩, t, _, _, g.left, g.right⟩

/-- Fare threshold test, used together with the station width-domain conditions. -/
def Above (h : ℝ) (x : Qty) : Prop :=
  h * g.j < x g.left ∧ h * g.j < x g.right

abbrev High := g.Above g.hi
abbrev Low := g.Above g.lo

abbrev Match (t : Terrain l fun _ => a) : Prop :=
  t.colors g.left = t.colors g.right ∧ g.b.Same t.venue

structure Open (D : Daylight S) (t : Terrain l fun _ => a) : Prop where
  good : (g.site t).Good
  cradle : g.n.Supports g.b
  day : Daylight.Compact p a g.K
  pos : 0 < g.σ
  speed (i) : g.σ ≤ g.w i
  horizon : D.horizon g.n.ref g.K g.σ ≤ g.hi
  aperture : 0 < g.j
  ordered : g.lo ≤ g.hi
  clear : (g.site t).Clear g.lo
  colors {c} : c ∈ g.pair.face → t.colors c ∈ interior g.K

structure Approval (D : Daylight S) {I : Type} (U : UFrame I)
    (T : I → Terrain l fun _ => a) (t : Terrain l fun _ => a) : Prop extends g.Open D t where
  climate : Terrain.Climate U g.pair.face T t
  sync : ∀ᶠ i in U.f, g.Match (T i)

abbrev patch (t : Terrain l fun _ => a) (x : Qty) : Link.Patch l :=
  ⟨g.pair.x, g.pair.y, t.venue.quake g.pair.x, g.pair.face, t.colors, fun c => x c,
    t.colors g.left, g.w⟩

def price (t : Terrain l fun _ => a) (x : Qty) : ℝ :=
  (g.patch t x).volume g.j

variable {g} {D : Daylight S} {t : Terrain l fun _ => a}

lemma Open.twin (h : g.Open D t) : g.pair.Good :=
  ⟨h.good.sane.diff, h.good.left, h.good.right⟩

lemma Open.low (h : g.Open D t) {x} (h' : g.High x) : g.Low x :=
  have hj : 0 ≤ (g.j : ℝ) := by exact_mod_cast h.aperture.le
  have m := mul_le_mul_of_nonneg_right h.ordered hj
  ⟨lt_of_le_of_lt m h'.1, lt_of_le_of_lt m h'.2⟩

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
