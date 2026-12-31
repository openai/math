module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.License
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Issue
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Chamber
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorStage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Hitch
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Corona
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Shelf

/-!
# Career authorization

The opening act at a persona certifies bare calories,
pricing licenses and barometric fare.
We price at real velocities from plots at rational velocities.
`CareerLaw` authorizes it given horizontal and plot-era approvals.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

open CategoryTheory.Langlands
open Lander Author Mandate BoxOffice Cuisine Quest
open scoped Ac

section
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
  [LocalCore C] [SemTensor C] [TailTensor C] [Serre.Available.{0}]

/-- Opening credential. -/
structure Opening (a : Persona b y) (B : Board) : Prop
    extends a.Listed (B.c.emblem l) where
  agency : Agency B l
  locale : HaveLocale
  head : ∃ H : Head a.site, H.Enough B.c B.g.min
  signed {H : Head a.site} : H.Good B.c → a.Signed H
  calories : ∃ vol, Calories (Quest.station a.cab) a.cab.bare.lamp vol
  ready {t : Stereo.Twin} : t.Good → t.face = a.site.F →
    Tide.Ready U b.run.buttons (fun _ => S.clock.totalDim) t a.m
  rich : a.site.s.Rational → Rich a.cab a.curtain
  shines (j : ℚ) : Shines a.cab a.curtain j

variable {a : Persona b y} {B : Board}

theorem Listed.opening [SpringAPI] [CableKit] [Supply.Vacuum.VacuumKit]
    [HaveLocale] [DayLaw] [PrintLaw] [License] [StageKit]
    (s : Agency B l)
    (h : a.Listed (B.c.emblem l))
    (c : P.Cafe (b.H.ore S))
    (plot : ∀ w, (a.site.drive w).Good → ∀ q : Plot (a.site.drive w),
      q.Approved B.c B.g → Wealthy (a.cab.drive w) q.e) :
    a.Opening B := by
  have := s.estate
  have e := h.good.exists_head s.basic B.g.min
  have k := h.toPlaying.calories c h.enlisted.warm
  have r (w) (g : (a.site.drive w).Good) (rat : (a.site.drive w).s.Rational) :
      Rich (a.cab.drive w) a.curtain := by
    have hd := h.drive g
    refine ⟨hd.fair c, hd.aboard, ?_⟩
    intro Ω pos
    obtain ⟨_, v⟩ := e
    obtain ⟨_, _, ok⟩ := s.cast rat g (v.drive w) pos
    exact ⟨_, plot w g _ ok⟩
  have gc : GoodCab a.cab a.curtain := by
    refine ⟨h.good, ?_⟩
    filter_upwards [h.good.drive_rat] with w g rat
    exact r w (g rat) rat
  refine ⟨h, s, inferInstance, e, fun g => h.signed g, k, ?_,
    r a.site.s.w h.good, License.shines gc⟩
  intro t good face
  obtain ⟨_, u, v⟩ := h.under
  exact Tide.Ready.of_cafe h.enlisted.warm c (v.const U).season
    (.of_forall fun _ => h.w) u ((v.const U).seasonIn _) h.ok good (face.symm ▸ h.covers)

end

class CareerLaw : Prop where
  agency {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    (l : S.Scope p) {B : Board} :
    B.c.Basic → B.g.Reigns → B.g.Vantage → B.g.Proper → Agency B l
  opening
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I}
    {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape P D}
    {b : Album x U}
    [LocalCore C] [SemTensor C] [TailTensor C] [Serre.Available.{0}]
    {a : Persona b y} {B : Board} :
    Agency B l → a.Listed (B.c.emblem l) → P.Cafe (b.H.ore S) →
    (∀ w, (a.site.drive w).Good → ∀ q : Plot (a.site.drive w),
      q.Approved B.c B.g → Wealthy (a.cab.drive w) q.e) →
    a.Opening B

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
