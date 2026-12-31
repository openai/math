module

public import OAI.NumberTheory.Langlands.LatticeModifications.Struck
public import OAI.NumberTheory.Langlands.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate.Coupling

/-!
# Coupling target for a residual pair

Here the two prototype scans for the matched pair of jobs are specified
literally by framed strings; comparing actual sites to these prototypes
is outside this interface. In particular the assumptions of residual
tags and of an exact Teichmüller increment at the struck panel are on
the prototypes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {n : ℕ} {E : Type}

def Profile.postIndex (P : Profile n E) :
    (j : P.Panel) → Fin (P.pairs (P.payor j))
  | .inl i => i
  | .inr _ => (0 : Fin 1)

namespace FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (q : l.Quake) {s : Bool}

open Fr Real BankSpec

local notation "P" => q.profile s
local notation "O" => unitBall (Tilt p (Cp p))
local notation "W" => AinfQ p (Cp p)

/-- Plate at literal frames. -/
def mount (x : (q.tags s).Framed) (h : MGL S.n (Adele F)) :
    l.Plate q.shape s where
  h := h
  z i := (q.tag i).z
  vertex := x.latFrame
  aux i := x.auxFrame i ()

lemma presents_mount (x : (q.tags s).Framed) (h) :
    q.Presents (q.mount x h) x.string where
  z _ := rfl
  vertex _ := rfl
  aux _ := rfl

variable (x y : (q.tags s).Framed) (h k : MGL S.n (Adele F))
    (t : S.clock.Color) (j : (q.profile s).Panel)

abbrev StrutPanel := q.shape.panel s ((P).payor j) ((P).postIndex j)

set_option backward.isDefEq.respectTransparency.types false in
structure Castel
    (α : O) (v v' : ((P).step j).UpperIdx → O)
    (m : ((P).shot j).Bank W) (low high : ℝ) : Prop where
  split : ∀ d, Mate d (l.splitBasis ((P).payor j)) 1
  rank : ((P).step j).rank = 1
  residual : ∀ i, q.tag i = Tag.residual ..
  ref : (q.mount x h).ref ((P).payor j) = (q.mount y k).ref ((P).payor j)
  basic : S.clock.Basic t
  cover : Slab.Cover p (q.shape.slab p s t (b := (P).payor j))
  ready side : Cursor.Ready (q.arr s) p (striker t (q.StrutPanel j) side)
  pos : 0 < low
  higher : low ≤ high
  twin_start : (P).payor j = none → ∀ w : q.shape.Horizon s ((P).payor j), ∀ f,
    Twin (high * exp (-(q.shape.slab p s t w).start) / p.val)
      (x.latFrame 0 f) (y.latFrame 0 f)
  matches_desk (w : q.shape.Horizon s ((P).payor j)) :
    Matches (low * exp (-(q.shape.slab p s t w).start))
      (x.bank ((P).seat w)) (y.bank ((P).seat w))
  twin_pred :
    Mimics (high * exp (-S.clock.extraTime t (q.StrutPanel j) false))
      (x.bank ((P).pred j)) (y.bank ((P).pred j))
  diff : y.data.before j =
    x.data.before j * ((P).step j).upper
      (fun a => WittVector.teichmuller p (α * v a))
  ne : α ≠ 0
  prim : ∃ a, IsUnit (v a)
  approx : ∀ a, ‖v a - v' a‖ ≤ exp (-(low * exp (-S.clock.extraTime t (q.StrutPanel j) false)))
  extrudes : (P).Extrudes j v' m

def Casts : Prop :=
  ∀ (α : O) (v v' : ((P).step j).UpperIdx → O)
    (m : ((P).shot j).Bank W) (low high : ℝ),
    q.Castel x y h k t j α v v' m low high →
    (q.mount x h).Coupling (q.mount y k) t ((P).payor j) ((P).postIndex j)
      (x.bank ((P).pred j))
      (x.bank ((P).struck j) * ((P).shot j).includeFrame m)
      (-Real.log ‖α‖) low high

end FieldSetup.Scope.Quake

def CastelLaw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} (q : l.Quake)
    {s : Bool} (x y : (q.tags s).Framed) h k t j, q.Casts x y h k t j

end OAI.NumberTheory.Langlands.LatticeModifications
