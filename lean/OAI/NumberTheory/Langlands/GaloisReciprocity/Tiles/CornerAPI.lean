module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FrameAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Levels
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Layout

/-!
# Crossing and fourth corner

A reel collects a frame band, texture and board answer.
The edge test is a static pairing test on the unbonused readings,
allowing a negligible exceptional set of primes.

Interpretation of results:
* Crossing two reels gives a lower bound on their answer pairing.
  Includes the case with ports, e.g. the shear comparisons.
* When using one Drum, the frames are close after centering.
* When alignment information already available, transfer edge
  bounds across three auxiliary reel comparisons to the fourth
  corner of a square.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

section

variable {L : Mill} {A : Alphabet} {D : Drum A} {s : Side}
  {J : Type} {b : Band}

structure Reel (L : Mill) (D : Drum A) (s : Side) (J : Type) where
  band : Band
  texture : Texture L D s J
  z : L.F.board.Flag A

namespace Reel

variable (R : Reel L D s J)

def center (C : Climate L.S) : L.F.board.Flag A :=
  D.center C (copies (Nat.card J) s) R.z

def level : ℝ := D.level R.texture.X

variable [Scope] [Clock] [Tick]

abbrev window (i : Row) : Band := R.band.cell i

abbrev stroke (i : Row) (j : J) : Stroke L D s (R.window i) :=
  R.texture.stroke _ j

abbrev roster : Roster where
  groups := Groups
  m := R.band.m
  band := R.window

abbrev recipe [Fintype J] [Nonempty J] (C : Climate L.S) :=
  R.texture.recipe C R.roster

end Reel

end

section

variable [Scope] [Clock]

variable {L : ∀ [Tick], Mill}
  (C : ∀ [Tick], Climate L.S)
  {A B E : ∀ [Tick], Alphabet}
  {D : ∀ [Tick], Drum A}
  {D' : ∀ [Tick], Drum B}
  {s : Side} {J : Type}
  {b c : ∀ [Tick], Band}

namespace Reel

structure Runs [Fintype J] [Nonempty J] (R : ∀ [Tick], Reel L D s J) : Prop where
  journey : Journey L s R.band
  ready : Recipe.Ready (R.recipe C)
  steam : Steam (R.recipe C) R.z

structure Framed [Fintype J] [Nonempty J] (R : ∀ [Tick], Reel L D s J) (ε : HR) : Prop
    extends Runs C R where
  cal : Texture.Calibrated R.texture R.roster ε

end Reel

structure Stroke.Lit (x : ∀ [Tick], Stroke L D s b) : Prop where
  bench : Bench L s b
  cheap : Cheap (x.flag C)

/-- The edge test on one lens, with prime k. No codec hypotheses. -/
def Edge (x : ∀ [Tick], Stroke L D .low b) (y : ∀ [Tick], Stroke L D' .high c)
    (p : ∀ [Tick], Port A E) (q : ∀ [Tick], Port B E)
    (k : ∀ [Tick], Nat.Primes) (ε : HR) : Prop :=
  ∀ (i : ∀ [Tick], x.pix.pane) (j : ∀ [Tick], y.pix.pane),
    Often (0 < (shot .low k).area (x.pix.shape i) (y.pix.shape j)) →
    ink y.level - ε ≤ dot (L.S.run p (x.tag C i)) (L.S.run q (y.tag C j))

/-- Linkage plus tests up to a rare set relative to source macro width. -/
def Route (L : ∀ [Tick], Mill) (s : Side) (b c : ∀ [Tick], Band)
    (P : (∀ [Tick], Nat.Primes) → Prop) : Prop :=
  Linked L s b c ∧
    ∃ Z : ∀ [Tick], Finset Nat.Primes, Rare b Z ∧
      ∀ k : ∀ [Tick], Nat.Primes, Often (zone (Band.gap s b c) k) → Often (k ∉ Z) → P k

namespace Reel

def Cross (R : ∀ [Tick], Reel L D .low J) (S : ∀ [Tick], Reel L D' .high J)
    (p : ∀ [Tick], Port A E) (q : ∀ [Tick], Port B E) (ε : HR) : Prop :=
  Route L .low R.band S.band (fun k => ∀ (i j : ∀ [Tick], Row) (u v : ∀ [Tick], J),
    Edge C (R.stroke i u) (S.stroke j v) p q k ε)

def Up (R : ∀ [Tick], Reel L D .low J) (y : ∀ [Tick], Stroke L D .high c) (ε : HR) : Prop :=
  Route L .low R.band c (fun k => ∀ (i : ∀ [Tick], Row) (u : ∀ [Tick], J),
    Edge C (R.stroke i u) y (.refl A) (.refl A) k ε)

def Down (S : ∀ [Tick], Reel L D .high J) (x : ∀ [Tick], Stroke L D .low b) (ε : HR) : Prop :=
  Route L .high S.band b (fun k => ∀ (j : ∀ [Tick], Row) (v : ∀ [Tick], J),
    Edge C x (S.stroke j v) (.refl A) (.refl A) k ε)

/-- Alignment with a given error. -/
structure Aligned (R : ∀ [Tick], Reel L D .low J) (S : ∀ [Tick], Reel L D .high J)
    (δ : HR) : Prop where
  gap_sq : gap2 (R.center C) (S.center C) ≤ δ
  left : gap2 (R.center C + L.F.board.play (D.low C)) 0 ≤ δ
  right : gap2 (S.center C + L.F.board.play (D.low C)) 0 ≤ δ
  norm_left : |dot (R.center C) (R.center C) - ink D.l| ≤ δ
  norm_right : |dot (S.center C) (S.center C) - ink D.l| ≤ δ

end Reel

/-- Direct shot geometry and budget of a return reel (high). -/
structure Seatback [Fintype J] [Nonempty J]
    (S : ∀ [Tick], Reel L D .high J) (b c : ∀ [Tick], Band) (d : ∀ [Tick], Shot) : Prop where
  start : Often (d.start = .low)
  valid : Often (d.Valid L.K)
  district : Often ((L.K.frob d.p) ^ d.j ∈ L.D.H)
  eqw : Often (b.w = c.w)
  delay : Often (Band.gap .low b c = Tiles.delay d)
  left : Often (Disjoint S.band.times b.times)
  right : Often (Disjoint S.band.times c.times)
  small : Negligible fuel (glim ((S.recipe C).mass / c.m))
  budget : Negligible fuel
    (glim ((S.recipe C).tank c / (Band.singleDen L.D d b c)))

end

class CornerAPI : Prop where
  crossing [Scope] [Clock] {L : ∀ [Tick], Mill} (h : Often L.Works)
    {C : ∀ [Tick], Climate L.S} (hc : Often C.Valid)
    {J : Type} [Fintype J] [Nonempty J]
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A} (hd : Drum.Good D)
    {B E : ∀ [Tick], Alphabet} {D' : ∀ [Tick], Drum B} (hd' : Drum.Good D')
    {R : ∀ [Tick], Reel L D .low J} {S : ∀ [Tick], Reel L D' .high J}
    (hr : Reel.Runs C R) (hs : Reel.Runs C S)
    {p : ∀ [Tick], Port A E} {q : ∀ [Tick], Port B E}
    {ε : HR} (he : 0 ≤ ε) (hcros : Reel.Cross C R S p q ε) :
    (Nat.card J : HR)^2 * (ink S.level - 2*ε) ≤
      dot (L.F.board.run p R.z) (L.F.board.run q S.z)
  align [Scope] [Clock] {L : ∀ [Tick], Mill} (h : Often L.Works)
    {C : ∀ [Tick], Climate L.S} (hc : Often C.Valid)
    {J : Type} [Fintype J] [Nonempty J]
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A} (hd : Drum.Good D)
    {R : ∀ [Tick], Reel L D .low J} {S : ∀ [Tick], Reel L D .high J}
    {ε η : HR} (he : 0 ≤ ε) (hr : Reel.Framed C R η) (hs : Reel.Framed C S η)
    (hcros : Reel.Cross C R S (.refl A) (.refl A) ε) :
    Reel.Aligned C R S ((Nat.card J : HR)^2 * (8*ε + 48*η))
  fourth [Scope] [Clock] {L : ∀ [Tick], Mill} (h : Often L.Works)
    {C : ∀ [Tick], Climate L.S} (hc : Often C.Valid)
    {J : Type} [Fintype J] [Nonempty J]
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A} (hd : Drum.Good D)
    {R : ∀ [Tick], Reel L D .low J} {S S' : ∀ [Tick], Reel L D .high J}
    {η : HR} (hr : Reel.Framed C R η) (hs : Reel.Framed C S η)
    (hs' : Reel.Framed C S' η)
    {b c : ∀ [Tick], Band} {d : ∀ [Tick], Shot} (hb : Seatback C S' b c d)
    {x : ∀ [Tick], Stroke L D .low b} {y : ∀ [Tick], Stroke L D .high c}
    (hx : Stroke.Lit C x) (hk : Often x.Kept) (hy : Stroke.Lit C y)
    {ε : HR} (he : 0 ≤ ε)
    (up : Reel.Up C R y ε) (down : Reel.Down C S x ε)
    {κ : HR} (size : Moderate κ (ink D.f)) (fee : Negligible κ ε)
    (left : Negligible κ (gap2 (R.center C) (S'.center C)))
    (right : Negligible κ (gap2 (S.center C) (S'.center C)))
    (cold : Negligible κ (gap2 (S'.center C + L.F.board.play (D.low C)) 0)) :
    ∃ δ : HR, Negligible κ δ ∧
      ink y.level - δ ≤ ink (hit d (x.flag C) (y.flag C))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
