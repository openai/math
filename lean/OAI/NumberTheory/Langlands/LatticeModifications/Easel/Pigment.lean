module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
public import Mathlib.Data.PNat.Basic

/-!
# Unary paint recipes

Single-color positive and negative tokens in a legacy-plus-literal deck.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply

inductive Tone
  | old
  | mid
  | literal
  deriving DecidableEq

/-- One color; on some lanes the dyadic realization with dust of arity `fan+1`,
on others the legacy realization with binary dust. Optional intermediate
lanes with the legacy dust and dyadic step. -/
structure Scheme where
  col : Col
  fan : ℕ+
  tone : ℕ → Tone

def Scheme.face (S : Scheme) : Face := {S.col}

/-- The design knobs read at a token. We keep only three draft numbers
(the last, `v`, has positive value on designs). -/
structure Dials where
  n : ℕ
  u : ℕ
  v : ℕ+

def dials (d : Draft) : Dials := ⟨d.n, d.fee 1, ⟨d.count 1, Nat.succ_pos _⟩⟩

namespace Dials

variable (h : Dials)

def M := 2 ^ h.v.val

/-- Dyadic unit. -/
def z : ℚ := (h.M : ℚ)⁻¹

def beta : ℚ := ((h.u : ℚ) + 1)⁻¹

/-- Enlarged dyadic step. -/
def enlarged : ℚ :=
  ⌈(h.M : ℚ) * (mesh h.n + h.beta)⌉₊ * h.z

def step (b : Tone) : ℚ :=
  if b = .old then mesh h.n else h.enlarged

end Dials

/-- Width multiplier on ordinary step words from one tone. -/
def stretch (d : Draft) (b : Tone) : ℚ :=
  (dials d).step b / mesh d.n

/-- Uniform formula for all tokens. The base has a head and `k` siblings.
There are `g` grains; each has `w` ordinary chips. The head is the
marker payment for markers (where `k=0`). -/
structure Pigment where
  k : ℕ := 0
  head : ℚ
  g : ℕ := 0
  w : ℕ+
  chip : ℚ := 1

structure Brush where
  p : Pigment
  col : Col
  t : Token

namespace Brush

variable (b : Brush)

def plus (j : ℕ) : Request :=
  .core b.t 1 j b.col b.p.head

def minus (i j : ℕ) : Request :=
  .core b.t 0 (i*b.p.w + j) b.col b.p.chip

def paid : Badges :=
  (Finset.range (b.p.k+1)).image fun j => (b.plus j).badge

def grain (i : ℕ) : Badges :=
  (Finset.range b.p.w).image fun j => (b.minus i j).badge

def grains : Finset Badges :=
  (Finset.range b.p.g).image b.grain

def badges : Badges :=
  b.paid ∪ b.grains.biUnion id

end Brush

namespace Scheme

variable (S : Scheme)

def literalDust (h : Dials) : Pigment :=
  { head := h.z/4, k := 4*h.M-1, w := S.fan, g := 2*h.M, chip := h.z }

def oldDust (h : Dials) : Pigment :=
  { head := h.beta, g := h.v, w := 1, chip := (h.v.val : ℚ)⁻¹ }

def brush (h : Dials) (t : Token) : Brush where
  p :=
    match t.kind with
    | .step .. => { head := h.step (S.tone t.addr.lane), w := 1 }
    | .mark .. =>
      { head := if S.tone t.addr.lane = .literal then h.z else thin h.n, w := 1 }
    | .dust .. => if S.tone t.addr.lane = .literal then S.literalDust h else oldDust h
  col := S.col
  t := t

variable (d : Draft)

def base (A : Tokens) : Badges := A.biUnion fun t => (S.brush (dials d) t).paid

def dust (A : Tokens) : Finset Badges := A.biUnion fun t => (S.brush (dials d) t).grains

/-- The badge to use when pricing a mark. On other tokens we follow
the legacy convention (only marks needed for prices). -/
def tag (t : Token) : Badge :=
  match t.kind with
  | .mark .. => ((S.brush (dials d) t).plus 0).badge
  | _ => t.markBadge

/-- A test increment touches a literal lane. -/
def Color (A : Badges) : Prop := ∃ x ∈ A, S.tone x.lane = .literal

instance (A : Badges) : Decidable (S.Color A) := by
  unfold Color
  infer_instance

def arity (A : Badges) : ℕ+ := if S.Color A then S.fan else 1

/-- One-tray eligibility for physical bookkeeping. -/
structure Legible (T : Tray) : Prop where
  names : T.Names
  shape : ∀ p ∈ T, p.shape = S.face
  draft : ∀ p ∈ T, p.draft = d
  includes : ∀ p ∈ T, ∀ t ∈ p.lane.tokens, (S.brush (dials d) t).badges ⊆ p.badges

/-- Unary siblings. -/
structure Choir {I : Type} {U : UFrame I} (D : Deck U) (t : Tempo U) : Prop where
  valid : D.Valid
  nonempty : D.Nonempty
  shape : ∀ p ∈ D, p.shape = S.face
  tempo : ∀ p ∈ D, p.tempo = t

/-- Mixed positivity is used only with *no* literal lanes (between
old and intermediate), or with *no* old lanes (between intermediate
and literal). -/
def Can {I : Type} {U : UFrame I} (D : Deck U) : Prop :=
  (∀ p ∈ D, S.tone p.name ≠ .literal) ∨ (∀ p ∈ D, S.tone p.name ≠ .old)

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
