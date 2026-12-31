module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Photo
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Drawer
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Link

/-!
# Possession

What one owns at a persona, from the literal annual photo.
A bought invoice pays out exactly this on the era bounty.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona
open Lander Author Mandate BoxOffice
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {x : Tape P D}
  {b : Album x U}
variable (a : Persona b y)

variable [Serre.Available.{0}]
  (H : Head a.site) (d : Bool)

/-- Page certificates available at this head. -/
structure Signed : Prop where
  page (d : Bool) : (a.photo H d).Page (fun _ => S.clock.totalDim)
  lights (d : Bool) (n) : (b.run.years.stage U).Lights n (a.site.side d) a.m

theorem Playing.signed [DayLaw] {a : Persona b y} (h : a.Playing)
    (ci : U.CI) {q} (w : P.Warm q) (dim : q.d = S.clock.totalDim)
    {border} {H : Head a.site} (lit : H.Lit border) (ink : b.Ink border) :
    a.Signed H where
  page d := ink.page (h.visible ci w dim lit d)
  lights d n := by
    obtain ⟨_, age⟩ := (h.visible ci w dim lit d).age
    exact age.lights n

open Wall AG AG.Space
variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
  [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]

/-- A salary for each weight. What that weight earns on side `d`. -/
abbrev possession (f : Creator (shape H)) (n : Seal.Mode) :=
  f.salary (A := H.D.A) (d := dial H d) (a.bounty H d n)

variable {a H d} {f : Creator (shape H)} {X : H.D.Rig}

theorem Signed.invoice (h : a.Signed H)
    {w : BoxOffice.Credits l} {p : Peak.Invoice (H.counter d X).dir}
    (pay : Owed H d f w p) (n : Seal.Mode) (Z) :
    p.read ((a.bounty H d n).stamp Z X) = a.possession H d f n w Z :=
  Paid.salary pay ((h.page d).pays n) (h.lights d n).staffed Z

theorem Signed.slip (h : a.Signed H) {m c N r u t}
    {g : Slip H.D.A (dial H d) X}
    (pay : Honors m c N r u (price H d f) t g) (n : Seal.Mode) (Z) :
    (a.bounty H d n).wage X g.s Z = a.possession H d f n t.weight Z :=
  Honors.salary pay ((h.page d).pays n) (h.lights d n).staffed Z

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
