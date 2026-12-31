module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.HatchJacket
public import OAI.NumberTheory.Langlands.LatticeModifications.Spots
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Horizontal wages at unary snapshots

`Registers` gives wages and comparisons at every admitted
photograph in an album. The run widths (both bare and fiscal) and
the year frame are fixed while the painted climate, deck and
records can change. At the actual frame we have in addition wage
transport along the travel walk.

Underlying facts:
* Mailbox enlists albums and books admission at covered locations.
* Wage printing: visible photos give salary bounties, coherent over
  year jogs.
* Such jogs also include the still pose. Thus e.g. we can compare
  wages on different models of the same measured stage. Across
  deck growth with the same model the bounties simply carry through.
  This includes tile steps in a walk.

Activation theorem package at end.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac

open Emission

open Author Rush Supply Lander

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D} {H : Fleet R p}

namespace Author.Album

variable {b : Album x U}

namespace Snap

/-- Take a photograph at this stage (slot and stage supplied; the stage
already includes its face). -/
abbrev capture (a : b.Snap) (j : ℕ) {g : Face} {B : Forecourt l}
    (s : B.Stage g) : a.Photo :=
  ⟨j,g,B,s⟩

/-- Keep deck, records and tray overrides, change the posed terrain. -/
abbrev again (a : b.Snap) {y} (t : Terrain l y) : b.Snap :=
  { a with y, t }

namespace Photo

variable [Serre.Available.{0}]
variable {a a' : b.Snap}

structure Issued (p₀ : a.Photo) (border : Legend.Patch l) : Prop extends
    p₀.Page (fun _ => S.clock.totalDim) where
  admitted : p₀.Admitted border
  visible : p₀.Visible border (fun _ => S.clock.totalDim)
  age : b.run.years.Age U b.run.buttons (fun _ => S.clock.totalDim) a.d p₀.g a.m
  lights (n : Seal.Mode) : (b.run.years.stage U).Lights n p₀.g a.m

structure Transfer (p₀ : a.Photo) (p₁ : a'.Photo) (J : S.Jog) (r : ℝ) :
    Prop extends p₀.Link p₁ J where
  delivers (n : Seal.Mode) :
    (b.run.years.stage U).Admits n p₀.g p₁.g a'.m →
    (p₀.bounty n).Delivers (p₀.compare p₁ J) (p₀.g.extendTo p₁.g) (p₁.bounty n)
      (b.run.years.next U n p₀.g a.m p₁.g a'.m) r

end Photo
end Snap

variable [Serre.Available.{0}]

/-- Wages at every admitted photograph. Offers along jogs and horizontal
augmentations; actual deliveries when the larger venue admits the smaller
(automatic if face unchanged). With records fixed this gives equality on
common scripts (`duet`). -/
structure Registers (b : Album x U) (border : Legend.Patch l) : Prop where
  issue {a : b.Snap} {p₀ : a.Photo} :
    p₀.Admitted border → p₀.Issued border
  transfer {a a' : b.Snap} {p₀ : a.Photo} {p₁ : a'.Photo} {J : S.Jog} {r} :
    p₀.Admitted border → p₁.Admitted border →
    J.Runs p₀.g a.t a'.t p₀.j → a.d ⊆ a'.d →
    Theme.Records.Augment U p₀.g a.m p₁.g a'.m r →
    p₀.Transfer p₁ J r
  duet {a : b.Snap} {y} {t : Terrain l y}
    {g : Face} {B B' : Forecourt l} {z : B.Stage g} {z' : B'.Stage g}
    {j : ℕ} {J : S.Jog} :
    let p₀ := a.capture j z
    let p₁ := (a.again t).capture j z'
    p₀.Admitted border → p₁.Admitted border →
    J.Runs g a.t t j → ∀ n : Seal.Mode,
    (p₀.bounty n).Duet (p₀.compare p₁ J) LinearMap.id (p₁.bounty n) Eq

variable {border : Legend.Patch l}

/-- Across a jog without pose change on the face, dues for the same stage carry directly. -/
theorem Registers.carries (h : b.Registers border)
    {g : Face} {B : Forecourt l} {z : B.Stage g}
    {a a' : b.Snap} {j : ℕ}
    (adm : (a.capture j z).Admitted border)
    (adm' : (a'.capture j z).Admitted border)
    (jog : FieldSetup.Jog.still.Runs g a.t a'.t j)
    (sub : a.d ⊆ a'.d) {r : ℝ}
    (aug : Theme.Records.Augment U g a.m g a'.m r)
    (n : Seal.Mode) :
    ((a.capture j z).bounty n).Carries ((a'.capture j z).bounty n)
      (b.run.years.next U n g a.m g a'.m) r := by
  have d := (h.transfer adm adm' jog sub aug).delivers n
    ((b.run.years.stage U).admits_here ..)
  change Wall.Ordnance.ChartBook.Bounty.Delivers _ (g.extendTo g) _ _ _ _ at d
  rw [Face.extendTo_self] at d
  apply Wall.Ordnance.ChartBook.Bounty.Delivers.carries
  refine Wall.Ordnance.ChartBook.Bounty.Duet.enlarge d ?_
  rintro _ _ ⟨_,_,w,rfl,rfl⟩
  exact congrArg B.call (eq_of_heq w.2)

end Author.Album

namespace Lander.Tape.Slot

variable {W : ℝ} {border : Legend.Patch l}

theorem admit_snap {o : x.Slot H} {h : 1 ≤ W} {y} {t : Terrain l y} {d m}
    {p₀ : (o.snap h t d m).Photo} (sp : P.film.Spots t p₀.g d m)
    (act : p₀.stage.Active border t p₀.j) :
    p₀.Admitted border :=
  ⟨(o.focus h sp).imp fun _ foc => ⟨foc,foc.under.covered sp.covers⟩, sp.covers, act⟩

variable [Serre.Available.{0}]

/-- Wage service at the actual frame. -/
structure Serves (o : x.Slot H) (border : Legend.Patch l) : Prop where
  evergreen : P.film.Evergreen
  year {W : ℝ} (h : 1 ≤ W) : (o.booth h).Registers border
  carries {W : ℝ} (h : 1 ≤ W) {y} {t : Terrain l y}
    {g f : Face} {B : Forecourt l} {z : B.Stage g} {j : ℕ} :
    g ⊆ f → t.Fits f → z.Active border t j →
    ∀ {δ : TempoBand frame} {i i' : (s.theme Index).Pad frame},
    (P.film.patch fun _ => t).Fits δ g f i →
    (P.film.patch fun _ => t).Fits δ g f i' →
    i.tempo ≤ i'.tempo → ∀ n : Seal.Mode,
    (((o.stop h t i).capture j z).bounty n).Carries
      (((o.stop h t i').capture j z).bounty n)
      ((bareDepot K n).walk (P.film.years fun _ => W)
        (P.film.patch fun _ => t) g f i i') 1

namespace Serves

variable {o : x.Slot H} (v : o.Serves border)
include v

theorem issue {h : 1 ≤ W} {y} {t : Terrain l y} {d m}
    {p₀ : (o.snap h t d m).Photo} (sp : P.film.Spots t p₀.g d m)
    (act : p₀.stage.Active border t p₀.j) :
    p₀.Issued border :=
  (v.year h).issue (admit_snap sp act)

theorem duet (h : 1 ≤ W) {y y'} {t : Terrain l y} {t' : Terrain l y'} {d m}
    {g : Face} {B B' : Forecourt l} {z : B.Stage g} {z' : B'.Stage g}
    {j : ℕ} {J : S.Jog}
    (sp : P.film.Spots t g d m) (sp' : P.film.Spots t' g d m)
    (act : z.Active border t j) (act' : z'.Active border t' j)
    (jog : J.Runs g t t' j) (n : Seal.Mode) :
    let p₀ := (o.snap h t d m).capture j z
    let p₁ := (o.snap h t' d m).capture j z'
    (p₀.bounty n).Duet (p₀.compare p₁ J) LinearMap.id (p₁.bounty n) Eq :=
  (v.year h).duet (a := o.snap h t d m) (z := z) (z' := z')
    (admit_snap sp act) (admit_snap sp' act') jog n

end Serves
end Lander.Tape.Slot

/-- Activation theorem package. At the rush frame, validity of
its fixed tempo (and countable incompleteness) will be activated by
the standard supply law in deriving this API, not required of users. -/
class BoothAPI : Prop where
  serve {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p}
      {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
      [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      {D : Vox R p C} {x : Tape P D} {H : Fleet R p}
      [Serre.Available.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
      {border : Legend.Patch l} (o : x.Slot H) :
      x.Mailbox H border → o.Serves border
  register {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {I : Type} {U : UFrame I}
      {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
      [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      {D : Vox R p C} {x : Tape P D}
      [Serre.Available.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
      {border : Legend.Patch l} {b : Album x U} :
      b.Enlisted border → U.CI → b.Registers border

end OAI.NumberTheory.Langlands.LatticeModifications
