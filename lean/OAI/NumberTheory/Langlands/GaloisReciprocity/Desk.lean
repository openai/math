module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Palette
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Terrain

/-!
# Station algebra: Desk

A desk comprises horizontal, strong and full palette, as well as wheels
holding inter-pitch diagrams on the strong palette. The wheel may itself
live in many different extensions interpreting the full language at ONE
pitch; switches specify certain between-pitch identities that are respected
persistently. A station (later) adds actual arithmetic interpretations.
Compare P8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections.Packet

/-- Station algebra. -/
structure Desk (t : Terrain) where
  /-- Horizontal palette (common across pitches, genuine horizontal cuts). -/
  H : Palette
  /-- Strong palette (many-pitch interpretations). -/
  S : Palette
  /-- Full palette (one pitch at a time). -/
  F : Palette
  /-- Horizontal-strong inclusion. -/
  hs : H.Emb S
  /-- Strong-full inclusion. -/
  sf : S.Emb F
  /-- Joint pitch diagram at a prime. -/
  wheel : t.good → Palette
  /-- Read strong cuts at pitch j. Pitch j lives at log-frequency
  `x + j log p` relative to pitch 0 at x. -/
  read : (p : t.good) → ℤ → S.Emb (wheel p)
  horizontal (p : t.good) (i : ℤ) {a} (x : H.pred a) :
    read p i (hs x) = read p 0 (hs x)
  periodic (p : t.good) (i : ℤ) {a} (x : S.pred a) :
    read p (i+t.N) x = read p i x
  /-- Rebase pitches: simultaneous shift. -/
  turn : (p : t.good) → ℤ → (wheel p).Emb (wheel p)
  turn_read (p : t.good) (k i : ℤ) {a} (x : S.pred a) :
    turn p k (read p i x) = read p (k+i) x
  /-- The decomposition `u v` (strong) at pitch i splits x (full) at pitch 0. -/
  Switch : t.good → ℤ → S.Single → S.Single → F.Single → Prop
  switch_compl {p i u v x} : Switch p i u v x → IsCompl u v

namespace Desk

variable {t : Terrain} (D E : Desk t)

/-- Horizontal-full inclusion. -/
def hf : D.H.Emb D.F := D.sf.comp D.hs

/-- Horizontal predicate on full language. -/
def Horiz {a} (x : D.F.pred a) : Prop := ∃ y, D.hf y = x

/-- A pitch extension reading the full language at zero. Others can be
read by rebasing. -/
structure Pitch (p : t.good) where
  ambient : Palette
  lift : (D.wheel p).Emb ambient
  focus : D.F.Emb ambient
  focus_sf {a} (x : D.S.pred a) : focus (D.sf x) = lift (D.read p 0 x)
  switch {i u v x} : D.Switch p i u v x →
    focus x ⊓ lift (D.read p i u) ⊔ focus x ⊓ lift (D.read p i v) = focus x

/-- The wheel extensions exist and jointly determine switches. -/
structure Rich : Prop where
  pitch (p : t.good) : Nonempty (D.Pitch p)
  switch {p i u v x} (h : IsCompl u v)
    (test : ∀ q : D.Pitch p,
      q.focus x ⊓ q.lift (D.read p i u) ⊔ q.focus x ⊓ q.lift (D.read p i v) = q.focus x) :
    D.Switch p i u v x

/-- Embedding, preserving the switch relation and all palettes.
Actions on wheel extras don't matter (our wheels will be generated). -/
structure Push where
  h : D.H.Emb E.H
  s : D.S.Emb E.S
  f : D.F.Emb E.F
  w : (p : t.good) → (D.wheel p).Emb (E.wheel p)
  s_hs {a} (x : D.H.pred a) : s (D.hs x) = E.hs (h x)
  f_sf {a} (x : D.S.pred a) : f (D.sf x) = E.sf (s x)
  w_read (p i) {a} (x : D.S.pred a) : w p (D.read p i x) = E.read p i (s x)
  switch {p i u v x} : D.Switch p i u v x → E.Switch p i (s u) (s v) (f x)

end Desk

end OAI.NumberTheory.Langlands.GaloisReciprocity
