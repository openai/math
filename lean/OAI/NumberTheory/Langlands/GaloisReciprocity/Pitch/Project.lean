module

public import OAI.NumberTheory.Langlands.CAT0Defs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound

/-!
# Pulse projection interface

Shared between forward exact pressure (u-marker prices) and inverse chamber (kicks).
Project a fresh-factor pulse on one high panel, obtaining a surface flag. Besides
basic board support bounds, provides a transfer rule from pointwise estimates on
matched pairs: low slot costs and motions propagate *through projection*. Iterated
at moderate lengths because the estimates are sharp up to negligible error.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

section Pulse

variable {g : Geo} {A B : Alphabet}

/-- Adjoin a fresh flag, interpolate with a mesh-specific gate image,
then add three static flags in order. -/
structure Pulse (g : Geo) (A B : Alphabet) where
  fresh : g.S.Flag B
  gate : g.Addr → (A.prod B).Gate (A.prod B)
  fraction : ℝ
  v₁ : g.S.Flag (A.prod B)
  v₂ : g.S.Flag (A.prod B)
  v₃ : g.S.Flag (A.prod B)

namespace Pulse

variable (p : Pulse g A B)

def finish (X : Screen g.S) (z z' : X.Flag (A.prod B)) : X.Flag (A.prod B) :=
  interp z z' p.fraction + X.play p.v₁ + X.play p.v₂ + X.play p.v₃

/-- Pulse at one address. -/
def single (X : Screen g.S) (z : X.Flag A) (a : g.Addr) : X.Flag (A.prod B) :=
  let h := X.adjoin z p.fresh
  p.finish X h (X.run (p.gate a).port h)

/-- Pulse on a high-panel restriction of a board flag. -/
def input (y : g.F.board.Flag A) (H : Box) : (g.F.slot (g.box .high H)).Flag (A.prod B) :=
  let T := g.stage y (g.box .high H)
  p.finish T.toScreen (T.base p.fresh) (T.act p.gate (T.base p.fresh))

end Pulse

/-- Data in one matched pair estimate. Think a lens joining the corresponding pixels.
`beam` has the board (not either slot) as its source. -/
structure Crossing (g : Geo) where
  p : Nat.Primes
  low : g.Addr
  high : g.Addr
  screen : Screen g.S
  beam : Beam g.F.board screen

/-- Good crossing between panels, relative to a chosen set of primes. -/
structure Crossing.OK (S : Set Nat.Primes) (L H : Box) (w : Crossing g) : Prop where
  mem : w.p ∈ S
  rk_cut {C} (u : g.F.board.Cut C) : rk (w.beam.cut u) = rk u
  shift : ∃ (z : g.K.Z) (k : g.K.G),
    let z' := z * g.K.disp w.p 1 k
    z.1.toAdd ∈ L.band.region ∧ z'.1.toAdd ∈ H.band.region ∧
    g.C.tag z = w.low ∧ g.C.tag z' = w.high

/-- Pulsing in the crossing screen. -/
def Crossing.after (w : Crossing g) (p : Pulse g A B) (y : g.F.board.Flag A) :=
  p.single w.screen (w.beam.flag y) w.high

/-- Negative pairing at the low address of the crossing. -/
def Crossing.cost (w : Crossing g) (z : w.screen.Flag A) (D : g.S.Flag B)
    (F : g.Addr → g.S.Flag (A.prod B)) : ℝ :=
  -(w.screen.adjoin z D).pair (w.screen.play (F w.low))

/-- Displacement at the low address of the crossing. -/
def Crossing.motion (w : Crossing g) (z : w.screen.Flag A) (D : g.S.Flag B)
    (k : g.Addr → (A.prod B).Gate (A.prod B)) : ℝ :=
  let h := w.screen.adjoin z D
  dist h (w.screen.run (k w.low).port h)

abbrev Geo.low (g : Geo) (y : g.F.board.Flag A) (L : Box) :=
  g.stage y (g.box .low L)

/-- Displacement after extending by a port. -/
def portMotion (X : Rack) (x : X.Flag A) (p : Port A B) (k : B.Gate B) : ℝ :=
  dist (X.run p x) (X.run k.port (X.run p x))

end Pulse

variable {I : Type} {U : UFrame I}

namespace Frame

variable (s : Frame U) {g : I → Geo} {A B C C' : I → Alphabet}

/-- Up to additive negligible error. -/
def CostLE (x y : U.H ℝ) := Negligible s.M (max (x - y) 0)

/-- Matched sequence. -/
abbrev Matches (_s : Frame U) (S : Set Nat.Primes) (L H : I → Box)
    (w : ∀ i, Crossing (g i)) : Prop :=
  ∀ᶠ i in U.f, Crossing.OK S (L i) (H i) (w i)

/-- Tame with common radius for all pixels. -/
def Uniform (F : ∀ i, (g i).Addr → (g i).S.Flag (C i)) : Prop :=
  ∃ r, Moderate s.M (U.cls r) ∧
    ∀ a : (∀ i, (g i).Addr), s.Soft r (fun i => F i (a i))

structure Safe (p : ∀ i, Pulse (g i) (A i) (B i)) (r : I → ℝ) : Prop where
  fraction : ∀ᶠ i in U.f, 0 ≤ (p i).fraction ∧ (p i).fraction ≤ 1
  fresh : s.Soft r (fun i => (p i).fresh)
  v₁ : s.Soft r (fun i => (p i).v₁)
  v₂ : s.Soft r (fun i => (p i).v₂)
  v₃ : s.Soft r (fun i => (p i).v₃)

/-- Transfer estimates. `r` is a moderate radius allowance per flag of the
pulse and for a fresh spectator on the output side. -/
structure Transfer (S : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ) (r : I → ℝ)
    (H : I → Box) (p : ∀ i, Pulse (g i) (A i) (B i))
    (y : ∀ i, (g i).F.board.Flag (A i))
    (z : ∀ i, (g i).F.board.Flag ((A i).prod (B i))) : Prop where
  norm :
    s.CostLE (U.cls fun i => dist (z i) 0)
      (U.cls fun i => dist ((p i).input (y i) (H i)) 0)
  pairing (D : ∀ i, (g i).S.Flag ((A i).prod (B i))) : s.Tame D →
    s.CostLE
      (U.cls fun i =>
        let X := (g i).F.slot ((g i).box .high (H i))
        ((p i).input (y i) (H i)).pair (X.play (D i)))
      (U.cls fun i => (z i).pair ((g i).F.board.play (D i)))
  port {C : I → Alphabet} (f : ∀ i, Port ((A i).prod (B i)) (C i))
      (k : ∀ i, (C i).Gate (C i)) :
    s.CostLE (U.cls fun i => portMotion (g i).F.board.toRack (z i) (f i) (k i))
      (U.cls fun i =>
        let X := (g i).F.slot ((g i).box .high (H i))
        portMotion X.toRack ((p i).input (y i) (H i)) (f i) (k i))
  /-- Low panel cost propagation. An affine-in-weight error is allowed termwise. -/
  cost {L : I → Box} {C C' : I → Alphabet}
      (D : ∀ i, (g i).S.Flag (C i)) (D' : ∀ i, (g i).S.Flag (C' i))
      (F : ∀ i, (g i).Addr → (g i).S.Flag ((A i).prod (C i)))
      (F' : ∀ i, (g i).Addr → (g i).S.Flag (((A i).prod (B i)).prod (C' i)))
      (e k : U.H ℝ) :
    s.Low L → s.Tame D → s.Soft r D' → s.Uniform F → s.Uniform F' →
    Moderate s.M e → Moderate s.M k →
    (∀ t : (∀ i, Crossing (g i)), s.Matches S L H t →
      s.CostLE (U.cls fun i => (t i).cost ((t i).after (p i) (y i)) (D' i) (F' i))
        ((U.cls fun i => (t i).cost ((t i).beam.flag (y i)) (D i) (F i)) +
          e + k * (U.cls fun i => w (t i).p))) →
    s.CostLE (U.cls fun i => ((g i).low (z i) (L i)).cost (D' i) (F' i))
      ((U.cls fun i => ((g i).low (y i) (L i)).cost (D i) (F i)) + e + k * U.std d)
  /-- Low panel movement propagation. -/
  motion {L : I → Box} {C C' : I → Alphabet}
      (D : ∀ i, (g i).S.Flag (C i)) (D' : ∀ i, (g i).S.Flag (C' i))
      (K : ∀ i, (g i).Addr → ((A i).prod (C i)).Gate ((A i).prod (C i)))
      (K' : ∀ i, (g i).Addr → (((A i).prod (B i)).prod (C' i)).Gate
        (((A i).prod (B i)).prod (C' i)))
      (e : U.H ℝ) :
    s.Low L → s.Tame D → s.Soft r D' → 0 ≤ e → Moderate s.M e →
    (∀ t : (∀ i, Crossing (g i)), s.Matches S L H t →
      s.CostLE (U.cls fun i => (t i).motion ((t i).after (p i) (y i)) (D' i) (K' i))
        ((U.cls fun i => (t i).motion ((t i).beam.flag (y i)) (D i) (K i)) + e)) →
    s.CostLE (U.cls fun i => ((g i).low (z i) (L i)).motion (D' i) (K' i))
      ((U.cls fun i => ((g i).low (y i) (L i)).motion (D i) (K i)) + e)

end Frame

/-- Iteration interface. `r` safe radius, `B` added to activation radius per step. -/
structure Projector (s : Frame U) (g : I → Geo)
    (S : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ) (r B : I → ℝ) : Prop where
  pos : 0 < U.cls B
  moderate : Moderate s.M (U.cls B)
  seed {A : I → Alphabet} (x : ∀ i, (g i).S.Flag (A i)) :
    s.Soft r x → ∃ y : ∀ i, (g i).F.board.Flag (A i),
      s.Activated g B y ∧ Negligible s.M (U.cls fun i => dist (y i) ((g i).F.board.play (x i)))
  pulse {A E : I → Alphabet} (p : ∀ i, Pulse (g i) (A i) (E i)) {R : I → ℝ}
      {y : ∀ i, (g i).F.board.Flag (A i)} {H : I → Box} :
    Moderate s.M (U.cls R) → s.Activated g R y → s.High H → s.Safe p r →
    ∃ z, s.Activated g (fun i => R i + B i) z ∧ s.Transfer S w d r H p y z

/-- Target pulse projection theorem. Choose weight 1 for inverse. -/
class Projection : Prop where
  get {I : Type} {U : UFrame I} (s : Frame U) (g : I → Geo)
      (S : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ) (r : I → ℝ) :
    (∀ᶠ i in U.f, (g i).F.Sound) →
    s.Budget g → S ∈ cofinite → (∀ᶠ i in U.f, ∀ p ∈ S, (g i).K.good p) →
    PNT.HasPNT PNT.primes w d → (∀ p ∈ S, |w p| ≤ 1) →
    0 < U.cls r → Moderate s.M (U.cls r) →
    ∃ B, Projector s g S w d r B

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
