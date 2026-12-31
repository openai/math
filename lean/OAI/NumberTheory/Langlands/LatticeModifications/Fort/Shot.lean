module

public import OAI.NumberTheory.Langlands.LatticeModifications.Throne
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Pawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Author.Album.Photo

/-!
# Actual era and unary sticker bills (stockade interface)

Fix a static unary palette. Each auxiliary experiment ("shot") is at a
specified diadem, rig, and wage axis (we record the rational yaw vector at
unit speed). Its counter, till, plate cuts, and viewing station below give
the vertical data in a `Palm.Pawn`. In particular the counter is at the
**plain** table; the same syntax can be used on either side of a bilateral
chamber experiment.

`Fort.Stock`: agreement, vertical bills, lamination (horizontal/vertical
interlock with arbitrarily small lag) for such a pawn.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Wall AG Supply PIT Emission

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

/-- One auxiliary experiment. -/
structure Shot (g : Rise l Unit) where
  D : Diadem g
  k : Crown D
  X : D.Rig
  v : (Costs.standard X.farm.param).ν → ℚ

/-- Sequence of experiments; apertures `a < A`, lag budget `ε` tending to zero
along `J`. -/
structure Salvo (g : Rise l Unit) where
  J : UFrame ℕ
  shot : ℕ → Shot g
  ε : ℕ → ℚ
  a : ℚ
  A : ℚ

namespace Shot

variable {y : ℕ → S.QuakeShape}
  (s : Shot g) (z : g.Tags) (G : Face) (t : Terrain l y)

def cost : VDivR s.X.farm.param :=
  (Costs.standard s.X.farm.param).cost (Lab.qr s.v)

abbrev stage := (s.k.table z).plain G (t.sched.paint G)

/-- Counter at the rig of this shot. -/
abbrev counter : Wall.Counter (g.shape g.base) G :=
  (s.stage z G t).book.q s.X

@[instance_reducible]
def axis : ℚ →+ (s.counter z G t).Yaw where
  toFun u := u • (s.v : (s.counter z G t).Yaw)
  map_zero' := zero_smul _ _
  map_add' u u' := add_smul u u' _

end Shot

variable {I : Type} {U : UFrame I} {K : Ac.{0}} [Tensor K]

section Era
open scoped Ac
open Lander Author

variable {E : Costumer K} {σ : Script} {P : Lander.Plate l E σ}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V} {b : Album x U}

abbrev Shot.photo (s : Shot g) (a : b.Snap) (z : g.Tags) (G : Face) (j : ℕ) :
    a.Photo where
  j := j
  g := G
  B := (s.k.table z).forecourt
  stage := s.stage z G a.t

@[instance_reducible]
def Salvo.pawn (w : Salvo g) (a : b.Snap) (z : g.Tags) (G : Face) (j : ℕ)
    (T : XP.Narrow b.run.years)
    (sh : ∀ i, (b.run.wide i).Shade (b.run.years i).lamp) :
    Palm.Pawn b.run.years U G a.m b.run.wide where
  t := T
  s := sh
  J := w.J
  a := w.a
  A := w.A
  ε := w.ε
  R _ := _
  S _ := g.shape g.base
  Q n := (w.shot n).counter z G a.t
  D n := (((w.shot n).photo a z G j).till (w.shot n).X).deposit
  v n := (w.shot n).v

end Era

variable {σ : Theme I} {x : Years K σ} {p : x.Wide} {G : Face} {m : σ.Records}

/-- Weak output; independent of repeat-year funding. -/
structure Stock (P : Palm.Pawn x U G m p) (b : x.Buttons) (d : ℕ → ℕ) : Prop where
  fits (n) : (P.D n).Fits b d
  aim (n) : XP.AimsAt G P.A (P.ρ n) (P.Q n).ledger.heading
  agrees : Shades.Agrees (M := x.machine m) P.s (m.station U G)
    (P.w.duo G P.A m) (P.t.duo G P.A m)
  laminate : Keel.Laminate P.J (m.station U G) P.k P.υ P.a P.A P.ε

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
