module

public import OAI.NumberTheory.Langlands.LatticeModifications.Atrise.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Globe
public import OAI.NumberTheory.Langlands.LatticeModifications.Poster
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch

/-!
# Asking for horizontal masks at cofinal widths

Positive receipts in the pair calculation. The spire asks
about one *actual* arithmetic reading at one sticker (through ordinary
issuance), sited at some sufficiently wide chosen pair of slots. Also at
that pair we ask for rectangular approximability.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide Atrise
open Pair.Illum ArithmeticShtukas Choreo
open scoped Ac

section Pair

variable [Serre.Available.{0}]
variable {f : Starlight} {I : Type} {U : UFrame I} {m : f.records I}
  {tt : Twin} {p : (f.years I).Buttons} {s : ℕ → ℕ}
  (h : Ready U p s tt m) (x : Pearl f U m tt.fx) (y : Pearl f U m tt.fy)
  (w : Interlaced tt.face x y)

omit [Serre.Available] in
theorem knotGraft (g : tt.Good) : tt.fx.Graft tt.fy tt.face :=
  ⟨by rw [g.left,g.right]; simpa using g.ne, rfl⟩

/-- The joint sticker. -/
abbrev jewel := joint x y (knotGraft h.good) w h.xy

/-- The rectangularity test of Punch, applied to the horizontal cut
on the joint sticker via bundle. -/
def Basin (k : Sb (meal U (f.lamp m) (jewel h x y w).slate.box)) : Prop :=
  let v := mealMap U (f.lamp m) (bundle x y (knotGraft h.good) w h.xy)
  ∀ b, (f.see U).sub b = (x.slate.fuse y.slate).pull (v.pull k) →
    Pair.stepBank U _ b 0

end Pair

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable (P : Stay W) {a : S.QuakeShape}
  (t : Terrain P.l fun _ => a) (θ : Tune P.l a) (j : ℚ)
  {I : Type} (U : UFrame I)
  (m : (P.seat.script.theme I).Records)

abbrev playing := W.hall.globe P.seat.dress

/-- Exposure rights at a viable Era (automatic). -/
abbrev Spun : Prop :=
  Ready (x := P.playing.years I) U (P.seat.dials I)
    (fun _ => S.clock.totalDim) θ.pair m

/-- Purchase on a pair. -/
def Receipt (h : P.Spun θ U m) (Ω : Worth.Mask S)
    (x : Pearl P.playing U m θ.pair.fx)
    (y : Pearl P.playing U m θ.pair.fy) : Prop :=
  ∃ w, ∃ k,
    Basin h x y w k ∧
    P.Accrues t θ j U m (jewel h x y w).toBuoy Ω k

/-- Horizontal masks achievable on some cofinal apertures at this Era.
Quantification is separately by mask; can pick different widths and slots
for different masks. -/
def Cofi (C : Worth.Patch S) : Prop :=
  ∀ (h : P.Spun θ U m) (Ω), C.Allows Ω →
    ∀ q, (θ.high j).Wide q →
      ∃ x y, P.Receipt t θ j U m h Ω x y ∧ q < x.fare + y.fare

variable {P t θ j U m} {C B : Worth.Patch S}

theorem Cofi.mono (h : P.Cofi t θ j U m C)
    (le : ∀ Ω, B.Allows Ω → C.Allows Ω) :
    P.Cofi t θ j U m B :=
  fun e Ω hx => h e Ω (le Ω hx)

theorem Cofi.only (h : P.Cofi t θ j U m none) (B : Worth.Patch S) :
    P.Cofi t θ j U m B :=
  h.mono fun _ _ => rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
