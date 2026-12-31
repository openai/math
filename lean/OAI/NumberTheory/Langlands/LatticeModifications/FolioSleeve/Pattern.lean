module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Wick

/-!
# Cuff: physical recipe for FolioSleeve
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

/-- One shape. Legacy and lit siblings. Per slot, lit grains request
arity parameter fan (the number of choices is one plus this). -/
structure Scheme where
  shape : Face
  fan : ℕ → ℕ+
  lit : ℕ → Bool

namespace Scheme

variable (S : Scheme)

/-- Promoted tokens: a wick on a lit lane.
The wick bound keeps the total premium negligible even over the
entire available inventory, while providing room per literal dust
to spare even a fastest step besides paying variance. -/
def lights (t : Token) : Prop :=
  S.lit t.addr.lane = true ∧ t.wick = true

instance (t : Token) : Decidable (S.lights t) := by
  unfold lights
  infer_instance

def eligible (x : Badge) : Bool :=
  letI : Nonempty Request := ⟨.aux 0 (0,0) 1 0⟩
  match Function.invFun Request.enc x.id with
  | .core t .. => t.wick
  | _ => false

/-- Touched by the promoted wick (on badges arising from tokens). -/
def Color (A : Badges) : Prop :=
  ∃ x ∈ A, S.lit x.lane = true ∧ eligible x = true

instance (A : Badges) : Decidable (S.Color A) := by
  unfold Color
  infer_instance

/-- On a lit grain (single slot), use that slot's fan.
Extended arbitrarily to other lit increments. -/
def arity (A : Badges) : ℕ+ :=
  if S.Color A then
    if h : A.slots.Nonempty then S.fan (A.slots.min' h) else 1
  else 1

/-- No use of legacy dust. -/
def Bright (A : Tokens) : Prop :=
  ∀ t ∈ A, S.lights t ∨ t.Dry

end Scheme

/-! ## Recipes

Step and marker identical to legacy.
Legacy dust exactly as before. Lit (promoted) dust is
one group of companioned grains of total width −1 on the slot ray,
in scaled units. Its rates are dyadic in these units (even powers of 2),
and the step and marker widths are dyadic rationals in these same units.
The scale factor `amp` tends to one. -/

/-- Common denominator of the step and marker widths. -/
def denom (n : ℕ) : ℕ :=
  n.factorial * ((n+1)*((Lane.history (n+1) n).card+1))

/-- Enough to retain many steps even on the mixed ray. -/
def float (n : ℕ) : ℚ := (n+1) * (mesh n + thin n)

def hike (h : Easel.Dials) : ℚ := float h.n + h.beta

def amp (h : Easel.Dials) : ℚ :=
  ⌈(1 + hike h) * h.M / denom h.n⌉₊ * denom h.n * h.z

/-- Support of a token's payment. Make it nonempty even for illegal
tokens. -/
def band (t : Token) : Face :=
  match t.kind with
  | .step k | .mark k _ => {(t.slot,k)}
  | .dust F => if F = ∅ then {(t.slot,0)} else F

/-- Multi-color brush. -/
structure Stroke where
  token : Token
  p : Easel.Pigment

namespace Stroke

variable (b : Stroke)

def atCol (c : Col) : Easel.Brush := ⟨b.p,c,b.token⟩

def paid : Badges := (band b.token).biUnion fun c => (b.atCol c).paid

def grain (i : ℕ) : Badges := (band b.token).biUnion fun c => (b.atCol c).grain i

def grains : Finset Badges := (Finset.range b.p.g).image b.grain

def badges : Badges := b.paid ∪ b.grains.biUnion id

end Stroke

namespace Scheme

variable (S : Scheme)

/-- In scaled units each of `2M` grains has width
`S.fan s * z` (thus dust debit `z`) per color, and
two faster companions of width `z/4` per color.
Here `M` is a power of two, `z=1/M`. -/
def litDust (h : Easel.Dials) (s : ℕ) : Easel.Pigment where
  g := 2*h.M
  w := S.fan s
  chip := h.z / amp h
  k := 4*h.M-1
  head := h.z / (4*amp h)

def unlitDust (d : Draft) (k : ℕ) : Easel.Pigment where
  g := d.count k
  w := 1
  chip := d.grain k
  head := d.surplus k

variable (d : Draft)

def stroke (t : Token) : Stroke where
  token := t
  p := match t.kind with
    | .dust F =>
      if S.lights t then S.litDust (Easel.dials d) t.slot
      else unlitDust d F.card
    | _ => { head := t.fee₀, w := 1 }

def base (A : Tokens) : Badges := A.biUnion fun t => (S.stroke d t).paid

def dust (A : Tokens) : Finset Badges := A.biUnion fun t => (S.stroke d t).grains

/-- Bookkeeping on a tray. -/
structure Legible (T : Tray) : Prop where
  names : T.Names
  shape : ∀ p ∈ T, p.shape = S.shape
  draft : ∀ p ∈ T, p.draft = d
  includes : ∀ p ∈ T, ∀ t ∈ p.lane.tokens, (S.stroke d t).badges ⊆ p.badges

/-- Siblings. -/
structure Choir {I : Type} {U : UFrame I} (D : Deck U) (t : Tempo U) : Prop where
  valid : D.Valid
  nonempty : D.Nonempty
  shape : ∀ p ∈ D, p.shape = S.shape
  tempo : ∀ p ∈ D, p.tempo = t

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
