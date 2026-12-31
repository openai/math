module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit

/-!
# Sensors for integer packing

A sensor implements a cheap *approximate* entropy reading. We expose
the operands and gates behind the construction. Individual reading
errors will be too large for the digit path. Rather than comparing to
perfect readings at every step, the packing proof uses fine structural
properties of one sensor.

This file is an interface to CM synthesis, not the packing proof.

All formulas here have scores in units √(log N), one sensor at a time.
Band horizon T. Exponent parameter `k` here is a **fixed large constant**,
not the log-iterate scale of the application.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

variable {M : Mission} {A B C : Alphabet}

/-- Reindex a flag by a permutation of labels: pullback.
Use `rename` when just a permutation is needed (not a Gate record). -/
def pull (g : Equiv.Perm A) : Port A A where
  get := g
  put _ := g.symm
  get_put _ := g.apply_symm_apply
  put_get := g.symm_apply_apply
  put_put _ _ _ := rfl

/-- Pullback on flags. -/
def rename {X : Rack} (g : Equiv.Perm A) (x : X.Flag A) : X.Flag A :=
  X.run (pull g) x

/-- Permute one factor, controlled by the other. -/
def steer (g : A → Equiv.Perm B) : Equiv.Perm (A.prod B) where
  toFun w := (w.1, g w.1 w.2)
  invFun w := (w.1, (g w.1).symm w.2)
  left_inv _ := by simp
  right_inv _ := by simp

/-- Overlay on separate factors. -/
def stack {X : Rack} (x : X.Flag A) (y : X.Flag B) : X.Flag (A.prod B) :=
  X.run (.left _ _) x + X.run (.right _ _) y

/-- Change coordinates pixelwise. -/
def Pixel.rotate {K : Sky} {S : Static} {F : Surface K S} {X : Shape K}
    (p : Pixel X) (g : p.pane → Equiv.Perm A) (x : (F.slot X).Flag A) : (F.slot X).Flag A :=
  p.fuse F (fun i => rename (g i) ((p.proj F i).flag x))

/-- Radix label. -/
abbrev circle (N : ℕ) [NeZero N] : Alphabet := .ofFinite (ZMod N)

namespace Stage

variable {L : Stage M}

/-- Approximation budget down to very small error, on the given alphabet. -/
def Budget (L : Stage M) (k : ℕ) (T : ℝ) (s : Side) (b : Band)
    (x : (L.slot s b).Flag A) : Prop :=
  ∀ r ∈ Set.Icc 1 (exp T), L.Stub s b (b.cost s k r) r (k / r) x

/-- The board response used in the positive sensor. We ask for
single-shot matching with error and charge, for either choice
of first band (the one to which the expense is charged). -/
structure Beacon (L : Stage M) (k : ℕ) (T : ℝ) (x : L.F.board.Flag A) : Prop where
  /-- Budget in a working band. -/
  budget (s : Side) (b : Band) (hb : FitsBand T b) :
    L.Budget k T s b ((L.atBand s b).flag x)
  matchesLens (s : Side) {b c : Band} (hb : FitsBand T b) (hc : FitsBand T c)
      {d : Shot} (hd : d.Valid L.K) (r : ℝ) (hr : r ∈ Set.Icc 1 (exp T)) :
    let X := L.X s b
    let Y := L.X s.flip c
    d.area X Y * dist
      ((L.F.left d X Y).flag ((L.atBand s b).flag x))
      ((L.F.right d X Y).flag ((L.atBand s.flip c).flag x)) ^ 2 ≤
    d.area X Y * (k / r : ℝ)^2 + b.cost s k r

/-! ### Negative sensor -/

/-- Negative sensor. W can include passive workspace. O is an
outer factor. -/
structure HideSensor (L : Stage M) (n : ℕ) [NeZero n] (V : Alphabet) where
  W : Alphabet
  O : Alphabet
  pad (b : Band) : (L.slot .low b).Flag (V.prod W)
  residue : L.S.Flag (O.prod (torus M.r n))
  coarse : O.prod (torus M.r n) → Fin M.r → ℝ

namespace HideSensor

variable {n : ℕ} [NeZero n] {V : Alphabet}
variable (h : L.HideSensor n V) (u : V → ℝ)

abbrev Grid := h.O.prod (torus M.r n)

abbrev carrier := (V.prod h.W).prod h.Grid

/-- Calling before the Y shift. -/
def plain (b : Band) : (L.slot .low b).Flag h.carrier :=
  stack (h.pad b) ((L.slot .low b).play h.residue)

/-- Y shift. -/
def shift (b : Band) (i : L.pane .low b) : Equiv.Perm h.carrier :=
  steer fun x => steer fun _ =>
    Equiv.addRight (-col n (L.dir .low b M.d i) (u x.1))

def call (b : Band) : (L.slot .low b).Flag h.carrier :=
  (L.pix .low b).rotate (h.shift u b) (h.plain b)

/-- The residue resolves the Grid coarsely (expressed by stability
under gates controlled by `coarse`). `plain` approximately cools V.
Both `plain` and `call` are cheap to much finer precision. -/
structure Good (k : ℕ) (T : ℝ) (N : ℕ) : Prop where
  close {b : Band} (hb : FitsBand T b) :
    dist (h.plain b) ((L.slot .low b).play
      (L.tag ((Port.left V _).trans (.left _ _)) (-(√(log N))⁻¹))) ≤
        k * √(T / log N)
  budgetPlain {b : Band} (hb : FitsBand T b) :
    L.Budget k T .low b (h.plain b)
  budgetCall {b : Band} (hb : FitsBand T b) :
    L.Budget k T .low b (h.call u b)
  coarse (y : h.Grid) (j : Fin M.r) :
    n * |h.coarse y j - atPoint y.2 j| ≤ exp (k * T)
  steady (C : Alphabet) (hc : log (Nat.card C) ≤ exp (2 * T))
      (g : (Fin M.r → ℝ) → Equiv.Perm C) :
    let a := L.S.run (.left _ C) h.residue
    dist a (rename (steer (fun y => g (h.coarse y))) a) ≤ k / √T

end HideSensor

/-! ### Positive sensor -/

/-- The positive sensor. bool = false is standard; true is coarse
(more noise). `echo` comes from a distant activation, `code` is
local (pixelwise). The final pad is an expression with four leaves. -/
structure Sensor (L : Stage M) (N : ℕ) [NeZero N] where
  W : Alphabet
  key : Type
  root : key
  echo : Bool → L.F.board.Flag W
  code : Bool → key → (s : Side) → (b : Band) → L.pane s b →
    L.S.Flag (W.prod (circle N))
  cool : L.S.Flag W
  warm : L.S.Flag W

namespace Sensor

variable {N : ℕ} [NeZero N] (h : L.Sensor N)

abbrev carrier := h.W.prod (circle N)

/-- Code operand. -/
def q (t : Bool) (u : h.key) (s : Side) (b : Band) : (L.slot s b).Flag h.carrier :=
  (L.pix s b).paint L.F (h.code t u s b)

/-- Pad tree. -/
def pad (t : Bool) (u : h.key) (s : Side) (b : Band) : (L.slot s b).Flag h.carrier :=
  let Z := L.slot s b
  let extend := Z.run (.left h.W (circle N))
  extend ((L.atBand s b).flag (h.echo t)) + h.q t u s b +
    extend (Z.play h.cool) + extend (Z.play h.warm)

/-- Grid including an outer factor. -/
abbrev Grid (M : Mission) (n : ℕ) [NeZero n] (O : Alphabet) :=
  O.prod (torus M.r n)

variable {n : ℕ} [NeZero n] {O : Alphabet}

/-- Translation of the circle by the row reading. -/
def turn (θ : ℝ) (b : Band) (offset : L.pane .high b → O → ℝ) (i : L.pane .high b) :
    Equiv.Perm ((Grid M n O).prod h.carrier) :=
  steer fun y => steer fun _ =>
    Equiv.addRight (row N (L.dir .high b M.d i) (atPoint y.2) θ (offset i y.1))

def probe (θ : ℝ) (b : Band) (offset : L.pane .high b → O → ℝ) :
    (L.slot .high b).Flag ((Grid M n O).prod h.carrier) :=
  (L.pix .high b).rotate (h.turn θ b offset)
    ((L.slot .high b).run (.right _ _) (h.pad false h.root .high b))

/-- A bounded rounding discrepancy. -/
def Few {N : ℕ} (x : ZMod N) : Prop :=
  ∃ a : ℤ, |a| ≤ 10 ∧ x = a

/-- Channels on W × Z stable to small errors in Z, or (given
a side tag) stable to side-information-controlled shifts with
small error. -/
structure Stable (k : ℕ) (T : ℝ) (z : L.S.Flag h.carrier) : Prop where
  motion {C : Alphabet} (x y : Port h.carrier C)
      (hw : ∀ a, (x.get a).1 = (y.get a).1)
      (small : Nat.card {a // ¬ Few ((y.get a).2 - (x.get a).2)}
        ≤ exp (-5 * T) * Nat.card C) :
    dist (L.S.run x z) (L.S.run y z) ≤ k / √T
  shear (A : Alphabet) (ha : log (Nat.card A) ≤ exp T)
      {C : Alphabet} (x y : Port (h.carrier.prod A) C) (d : A → ZMod N)
      (hwa : ∀ a, (x.get a).1.1 = (y.get a).1.1 ∧ (x.get a).2 = (y.get a).2)
      (small : ∀ a, Few ((y.get a).1.2 - (x.get a).1.2 - d (x.get a).2)) :
    let joint := stack z (L.thermal A (√(log N))⁻¹)
    dist (L.S.run x joint) (L.S.run y joint) ≤ k / √T

/-- Shear compatibility with the coarse root. Effects checked
on the individual operands. -/
def Shears (k : ℕ) (T : ℝ) (s : Side) (b : Band) (u : h.key) : Prop :=
  ∃ g : Equiv.Perm (h.W.prod h.W),
    (let a := stack (h.echo false) (h.echo true)
     dist a (rename g a) ≤ k / √T) ∧
    (let a := stack h.cool h.cool; rename g a = a) ∧
    (let a := stack h.warm h.warm; rename g a = a) ∧
    ∀ (i : L.pane s b) {C : Alphabet} (x y : Port (h.carrier.prod h.carrier) C),
      (∀ c, (x.get c).1.2 = (y.get c).1.2 ∧
        g ((x.get c).1.1, (x.get c).2.1) = ((y.get c).1.1, (y.get c).2.1)) →
      (∀ c, Few ((y.get c).2.2 - (x.get c).2.2 - (x.get c).1.2)) →
      let a := stack (h.code false u s b i) (h.code true h.root s b i)
      dist (L.S.run x a) (L.S.run y a) ≤ k / √T

/-- Two keys suffice to match the requested code across a prime
displacement (the branch can depend on pixel pair). -/
def Tracks (p : Nat.Primes) (s : Side) (b c : Band) (u : h.key)
    (ok : h.key → Prop := fun _ => True) : Prop :=
  ∃ v : Bool → h.key, (∀ j, ok (v j)) ∧
    ∀ (i : L.pane s b) (j : L.pane s.flip c) (z w : L.K.Z),
      ((L.pix s b).shape i).thick z ≠ 0 →
      ((L.pix s.flip c).shape j).thick w ≠ 0 →
      Joins L.K (shot s p) z w →
      ∃ l, ∀ t, h.code t u s b i = h.code t (v l) s.flip c j

/-- Positive sensor laws. -/
structure Good (k : ℕ) (T : ℝ) (n : ℕ) [NeZero n] : Prop where
  echo (t : Bool) : L.Beacon k T (h.echo t)
  echoMean (t : Bool) : (h.echo t).mean = 0
  coolMean : h.cool.mean = 0
  warmMean : h.warm.mean = 0
  bands (s : Side) {b : Band} (hb : FitsBand T b) :
    L.Budget k T s b ((L.slot s b).play h.cool) ∧
    L.Budget k T s b ((L.slot s b).play h.warm)
  budget (s : Side) {b : Band} (hb : FitsBand T b) (t : Bool) (u : h.key) :
    L.Budget k T s b (h.q t u s b)
  localCode (s : Side) {b : Band} (hb : FitsBand T b)
      (t : Bool) (u : h.key) (i : L.pane s b) :
    (h.code t u s b i).mean = 0 ∧ h.Stable k T (h.code t u s b i)
  to_low {b c : Band} (hb : FitsBand T b) (hc : FitsBand T c)
      (p : Nat.Primes) (hp : M.good p) (hp' : log p.val ≤ T) :
    h.Tracks p .high b c h.root (h.Shears k T .low c)
  to_high {b c : Band} (hb : FitsBand T b) (hc : FitsBand T c)
      (p : Nat.Primes) (hp : M.good p) (hp' : log p.val ≤ T) (u : h.key) :
    h.Tracks p .low b c u
  close {b : Band} (hb : FitsBand T b) :
    dist (h.pad true h.root .low b)
      ((L.slot .low b).play (L.tag (.right _ _) (√(log N))⁻¹)) ≤ k * √(T / log N)
  probes :
    ∃ O : Alphabet, log (Nat.card O) ≤ exp T ∧
      ∀ (θ : ℝ), N * |θ| ≤ n * exp (-(k : ℝ) * T) →
      ∀ (b : Band), FitsBand T b →
      ∃ o : L.pane .high b → O → ℝ,
        L.Budget k T .high b (h.probe (n := n) θ b o)

end Sensor

/-- Sensors at all working radices. -/
structure PackKit (L : Stage M) (k : ℕ) (T : ℝ) : Prop where
  hide (n N : ℕ) [NeZero n] (hr : DeepRange k T n N 1)
      (V : Alphabet) (u : V → ℝ) (hu : Negative k T N 1 V u) :
    ∃ h : L.HideSensor n V, h.Good u k T N
  read (n N : ℕ) [NeZero n] [NeZero N] (hr : DeepRange k T n N 1) :
    ∃ h : L.Sensor N, h.Good k T n

end Stage

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
