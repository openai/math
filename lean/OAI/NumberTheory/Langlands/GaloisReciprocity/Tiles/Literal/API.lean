module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Sheet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ray
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stage.DeepRefinement

/-!
# Real tiles: estimates

Calibration and crossing on arbitrary angular stages, interfacing
real tile codes and leaks with the corner argument and heights.

* Calibrate on macro bands (many rows), by binning entire tuples of
  real directions in a bounded normalized frame space.
* Edge tests: convert small expansion of the scalar box into low pairing
  deficit on all positive-area pane pairs. Conversely thinness follows
  on a direct shot with low deficit.
* Two-word slant estimate: edge tests for signed shears passed through
  pressure after full cooling on the low side. Here transferring
  the estimate to centered coordinates requires a pressure shift law.
* Two paths to cheapness: mesh budget; or raw very-deep readings
  (the latter for the given twist).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse
open scoped Pointwise

section Single

variable {M : Mission} {S : Sheet M} {A V : Alphabet}

namespace Setup

/-- Make room for a spare passive factor. -/
def Room (a : Setup S V A) (spool : Alphabet) : Prop :=
  ∃ p : Port spool A, a.mount.Apart p

/-- Negative probe before recoding (raw grid shift). -/
def raw (a : Setup S V A) (L : Stage M) (d : ℕ) (b : Band) (u : V → ℝ) :
    (L.slot .low b).Flag A :=
  (L.slot .low b).run a.input ((L.pix .low b).paint L.F
    (fun i => L.C.tag (Stage.hide V S.n (L.dir .low b d i) u) (-a.amp)))

variable [Scope] [Clock] [Tick]

/-- Pressure reel on a macro band: low ledger and answer. -/
def lowReel (a : Setup S V A) (L : Stage M) (d : ℕ) (bot : Bot L.toMill) (b : Band) :
    Reel L.toMill a.D .low (Axis M) where
  band := b
  texture := a.lowTex L d
  z := bot (b.layout L.toMill .low (Axis M) ((a.lowTex L d).flag L.C))

/-- Pressure reel on a macro band: high ledger and answer. -/
def highReel (a : Setup S V A) (L : Stage M) (d : ℕ) (bot : Bot L.toMill) (b : Band) :
    Reel L.toMill a.D .high (Axis M) where
  band := b
  texture := a.highTex L d
  z := bot (b.layout L.toMill .high (Axis M) ((a.highTex L d).flag L.C))

end Setup

/-- Exact sheet with no spectators. -/
def Sheet.straight (S : Sheet M) (V : Alphabet) (amp : ℝ) : Setup S V (S.Body V) :=
  ⟨amp,.refl _⟩

/-- Body alphabet as a product group. -/
abbrev Sheet.group (S : Sheet M) (V : Alphabet) [AddCommGroup V] : AddCommGroup (S.Body V) :=
  inferInstanceAs (AddCommGroup ((Tile.Tier M.r S.c × Tile.Tier M.r S.f) × V))

def Sheared {X : Alphabet} [AddCommGroup X] (t : Port X (X.prod X)) : Prop :=
  (∀ w, t.get w = w.2 - w.1) ∨ (∀ w, t.get w = w.1 + w.2)

/-- Roll time and box parameters into a budget for testing a prime from
a low band to a high band. -/
def Test (M : Mission) (d : ℕ) (B : Pack.Box ℝ) (prec : ℝ)
    (b c : Band) (p : Nat.Primes) (J : ℝ) : Prop :=
  M.good p ∧ ∃ z : ℝ, 0 ≤ z ∧ B.err + M.load d b + M.load d c + z ≤ J ∧
    B.Small prec z (M.value d p 1) B.carrier

/-- Probe at low band. Either pay both log-amplitudes or assume
the probe's range is extra small to neutralize the low one. -/
def Probe (M : Mission) (d : ℕ) (B : Pack.Box ℝ) (b c : Band)
    (u : V → ℝ) (z J : ℝ) : Prop :=
  ((∀ x, |u x| ≤ 1) ∧ B.err + M.load d b + M.load d c + z ≤ J) ∨
  ((∀ x, |u x| ≤ Real.exp (- M.load d b)) ∧ B.err + M.load d c + z ≤ J)

/-- Probe test with small expansion input. -/
def ProbeTest (M : Mission) (d : ℕ) (B : Pack.Box ℝ) (prec : ℝ)
    (b c : Band) (u : V → ℝ) (p : Nat.Primes) (J : ℝ) : Prop :=
  M.good p ∧ ∃ D : Set ℝ, (∀ x, u x ∈ D) ∧ ∃ z, 0 ≤ z ∧
    Probe M d B b c u z J ∧ B.Small prec z (M.value d p 1) D

/-- Probe hypotheses for reading the bill in the form of a thinness bound. -/
structure Record (M : Mission) (d : ℕ) (B : Pack.Box ℝ) (b c : Band)
    (u : V → ℝ) (D : Set ℝ) (J : ℝ) : Prop where
  inj : Function.Injective u
  mem (x : V) : u x ∈ D
  size : ∃ z : ℝ, 0 ≤ z ∧ Probe M d B b c u z J ∧
    ∃ t : Finset ℝ, D + D ⊆ (t : Set ℝ) ∧
      (t.card : ℝ) ≤ Real.exp z * Nat.card V

end Single

section Drum

variable [Scope] [Clock] {M : Mission}
  {V A : ∀ [Tick], Alphabet}

structure Paper (k : ℝ) (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ)
    (B : ∀ [Tick], Pack.Box ℝ) (prec : ∀ [Tick], ℝ)
    (S : ∀ [Tick], Sheet M) : Prop where
  world : World L P
  valid : Often (S.Valid k B prec)
  covers : Often (prec ≤ P)
  huge : Huge (glim P)

variable {S : ∀ [Tick], Sheet M}

structure Tune (prec : ∀ [Tick], ℝ) (a : ∀ [Tick], Setup S V A) : Prop where
  amp : Often (0 ≤ a.amp)
  size : Moderate base (glim (a.amp ^ 2 * (prec + 1)))
  prize : Moderate base (glim a.prize)

/-- Budget paid for a literal estimate. -/
def fee (k : ℝ) (a : ∀ [Tick], Setup S V A) (J : ∀ [Tick], ℝ) : HR :=
  ink (a.amp ^ 2 * k * J)

/-- Accessibility for low and high strokes. -/
structure OpenBand (a : ∀ [Tick], Setup S V A) (L : ∀ [Tick], Stage M)
    (d : ℕ) (b : ∀ [Tick], Band) : Prop where
  low (live : ∀ [Tick], Bool) : Stroke.Lit L.C (a.low L d b live)
  high (live : ∀ [Tick], Bool) : Stroke.Lit L.C (a.high L d b live)

/-- The principal estimates on a sheet. -/
structure Outcomes (d : ℕ) (k : ℝ) (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ)
    (B : ∀ [Tick], Pack.Box ℝ) (prec : ∀ [Tick], ℝ)
    (a : ∀ [Tick], Setup S V A) : Prop where
  good : Drum.Good a.D
  asphalt (w : Asphalt L P) {b : ∀ [Tick], Band} (hb : Window b) :
    OpenBand a L d b
  asphalt_probe (w : Asphalt L P) {b : ∀ [Tick], Band} (hb : Window b)
      (u : ∀ [Tick], V → ℝ) :
    Stroke.Lit L.C (a.probe L d b u)
  raw {b : ∀ [Tick], Band} (hb : Window b) (u : ∀ [Tick], V → ℝ) :
    gap2 (a.probeCold L d b u) (a.raw L d b u) ≤ ink (a.amp^2 * k)
  prize {b : ∀ [Tick], Band} (hb : Window b) (u : ∀ [Tick], V → ℝ) :
    dot ((L.slot .low b).play (a.D.cold L.C)) (a.probeCold L d b u) = ink a.prize
  power {b : ∀ [Tick], Band} (hb : Window b) (u : ∀ [Tick], V → ℝ) :
    gap2 (a.probeCold L d b u) 0 = ink a.prize
  cheap_probe {b : ∀ [Tick], Band} (hb : Window b) {u : ∀ [Tick], V → ℝ}
      (small : Negligible base (glim (a.amp ^ 2))) (cheap : Cheap (a.raw L d b u)) :
    Stroke.Lit L.C (a.probe L d b u)
  edged {b c : ∀ [Tick], Band} (hb : Window b) (hc : Window c)
      {p : ∀ [Tick], Nat.Primes} {J : ∀ [Tick], ℝ} (t : Often (Test M d B prec b c p J))
      {ε : HR} (hε : fee k a J ≤ ε)
      (x y : ∀ [Tick], Bool) :
    Edge L.C (a.low L d b x) (a.high L d c y) (.refl A) (.refl A) p ε
  probed {b c : ∀ [Tick], Band} (hb : Window b) (hc : Window c)
      {u : ∀ [Tick], V → ℝ} {p : ∀ [Tick], Nat.Primes} {J : ∀ [Tick], ℝ}
      (t : Often (ProbeTest M d B prec b c u p J))
      {ε : HR} (hε : fee k a J ≤ ε) (y : ∀ [Tick], Bool) :
    Edge L.C (a.probe L d b u) (a.high L d c y) (.refl A) (.refl A) p ε
  recorded {b c : ∀ [Tick], Band} (hb : Window b) (hc : Window c)
      {u : ∀ [Tick], V → ℝ} {D : ∀ [Tick], Set ℝ} {J : ∀ [Tick], ℝ}
      (r : Often (Record M d B b c u D J))
      {s : ∀ [Tick], Shot} (start : Often (s.start = .low))
      (hp : Often (M.good s.p)) (hj : Often (0 < s.j))
      (fit : Often (s.On (L.X .low b) (L.X .high c)))
      (area : Often (0 < s.area (L.X .low b) (L.X .high c))) :
    ∃ z : ∀ [Tick], ℝ, Often (0 ≤ z) ∧ Often (B.Thin prec z (M.value d s.p s.j) D) ∧
      ink (a.amp ^ 2 * z) ≤
        ink (a.high L d c true).level -
        ink (hit s ((a.probe L d b u).flag L.C) ((a.high L d c true).flag L.C))
        + fee k a J
  billed {b c : ∀ [Tick], Band} (hb : Window b) (hc : Window c)
      {J : ∀ [Tick], ℝ} (r : Often (B.err + M.load d b + M.load d c ≤ J))
      {s : ∀ [Tick], Shot} (start : Often (s.start = .low))
      (hp : Often (M.good s.p)) (hj : Often (0 < s.j))
      (fit : Often (s.On (L.X .low b) (L.X .high c)))
      (area : Often (0 < s.area (L.X .low b) (L.X .high c))) :
    ∃ z : ∀ [Tick], ℝ, Often (0 ≤ z) ∧ Often (B.Thin prec z (M.value d s.p s.j) B.carrier) ∧
      ink (a.amp ^ 2 * z) ≤
        ink (a.high L d c true).level -
        ink (hit s ((a.low L d b true).flag L.C) ((a.high L d c true).flag L.C))
        + fee k a J
  framed {bot : ∀ [Tick], Bot L.toMill} (eng : Engine bot)
      {b : ∀ [Tick], Band} (hb : Window b)
      (rows : ∀ i : ∀ [Tick], Row, OpenBand a L d (b.cell i))
      {z : ∀ [Tick], ℝ} (large : Huge (glim z)) (gap : base.log ≺ₙ glim z)
      {η : HR} (hη : fee k a (M.load d b + z) ≤ η) :
    Reel.Framed L.C (a.lowReel L d bot b) η ∧
    Reel.Framed L.C (a.highReel L d bot b) η

/-- Accessibility under deep synthesis. -/
def Deep (L : ∀ [Tick], Stage M)
    (B : ∀ [Tick], Pack.Box ℝ) (prec : ∀ [Tick], ℝ)
    (s : ∀ [Tick], Sheet M) : Prop :=
  ∀ {T : ∀ [Tick], ℝ}, Huge (glim T) → rate ≤ (glim T).exp →
  ∀ K : ℕ, Often (L.FullKit K T) →
    Often (K*T ≤ Real.log s.n) → Often (Real.log s.n ≤ Real.exp T) →
    ∃ spool : ∀ [Tick], Alphabet,
      ∀ {V A : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup s V A},
        Tune prec a →
        Negligible base (glim (a.amp ^ 2 * (T + B.err))) →
        (∀ [Tick], a.Room spool) →
        ∀ {b : ∀ [Tick], Band}, Window b → Often (Stage.FitsBand T b) →
          OpenBand a L M.d b

/-- Route hypothesis in the slanted estimate. -/
def Trail (L : ∀ [Tick], Mill) (b c : ∀ [Tick], Band)
    (P : (∀ [Tick], Nat.Primes) → Prop) : Prop :=
  Linked L .low b c ∧
    ∃ Z : ∀ [Tick], Finset Nat.Primes, Rare b Z ∧
      ∀ p : ∀ [Tick], Nat.Primes, Often (zone (Band.gap .low b c) p) → Often (p ∉ Z) → P p

/-- Slanted crossing estimate on an exact bonus sheet. -/
def Slant (d : ℕ) (k : ℝ) (L : ∀ [Tick], Stage M)
    (B : ∀ [Tick], Pack.Box ℝ) (prec : ∀ [Tick], ℝ)
    (a : ∀ [Tick], Setup S V (S.Body V)) : Prop :=
  ∀ {bot : ∀ [Tick], Bot L.toMill}, Engine bot →
  ∀ {b c : ∀ [Tick], Band}, Window b → Window c →
  ∀ {J : ∀ [Tick], ℝ}, Moderate base (fee k a J) →
    Trail L.toMill b c (fun p =>
      ∀ (i j : ∀ [Tick], Row), Often (Test M d B prec (b.cell i) (c.cell j) p J)) →
    ∀ [∀ [Tick], AddCommGroup V]
      (t : ∀ [Tick], Port (S.Body V) ((S.Body V).prod (S.Body V))),
      Often (fun [Tick] => @Sheared _ (S.group V) t) →
        -((Nat.card (Axis M) : HR)^2 * fee k a J) ≤
          dot (L.F.board.run (.left ..) ((a.lowReel L d bot b).center L.C))
            (L.F.board.run t (a.highReel L d bot c).z)

end Drum

structure Law (M : Mission) (d : ℕ) (k : ℝ) : Prop where
  two : 2 ≤ k
  sheet {B : Pack.Box ℝ} (box : B.Valid) {prec : ℝ} (depth : B.m ≤ prec) :
    ∃ S : Sheet M, S.Valid k B prec
  outcomes [Scope] [Clock] {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
      {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ} {S : ∀ [Tick], Sheet M}
      (paper : Paper k L P B prec S) {V A : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup S V A}
      (tune : Tune prec a) :
    Outcomes d k L P B prec a
  deep [Scope] [Clock] {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
      {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ} {S : ∀ [Tick], Sheet M}
      (paper : Paper k L P B prec S) :
    Deep L B prec S
  slant [Scope] [Clock] {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
      {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ} {S : ∀ [Tick], Sheet M}
      (paper : Paper k L P B prec S) (asphalt : Asphalt L P)
      {V : ∀ [Tick], Alphabet} {amp : ∀ [Tick], ℝ}
      (tune : Tune prec (S.straight V amp)) :
    Slant d k L B prec (S.straight V amp)

class LiteralAPI : Prop where
  law (M : Mission) (d : ℕ) : ∃ k, Law M d k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
