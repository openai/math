module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.AX
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Studio: the vertical static

The word chart system after grading, centering and passage to the limit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Entangle Var
open scoped Ac

abbrev Tree.channel (w : Tree) := w.pos × Fin 2

abbrev Phase (M : ModeAlg) (w : Tree) := w.pos → unitary M.Mat

variable {M : ModeAlg}

def Phase.probe {w : Tree} (p : Phase M w) (x : w.channel → ℝ) : M.Probe w.channel :=
  fun i => x i • (p i.1).val

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [LengthComplete C]

/-- Raw Studio data. -/
structure Studio (M : ModeAlg) (X : C) where
  reg (w : Tree) (c : Col) : Sb (c.eval (w.eval X)) → Prop
  d (w : Tree) (c : Col) (p : Phase M w) : Chart (Sb (c.eval (w.eval X))) w.channel

namespace Tree

def fst {w v : Tree} (i : w.channel) : (w.pair v).channel :=
  (.inl i.1, i.2)

def snd {w v : Tree} (i : v.channel) : (w.pair v).channel :=
  (.inr i.1, i.2)

end Tree

namespace Studio

variable {X : C} (s : Studio M X)

def β (M : ModeAlg) : Fin 2 → ℝ :=
  ![M.a⁻¹, 1]

open scoped Matrix.Norms.Elementwise

abbrev cut (X : C) (w : Tree) (c : Col) :=
  Sb (c.eval (w.eval X))

/-- Spectator cylinder for v on the right. -/
def cyl {w : Tree} (v : Tree) {c : Col} (K : cut X w c) : cut X (w.pair v) c :=
  ((c.af (tRight (v.eval X)) (w.eval X)).inv).push (K.tensor ⊤)

abbrev along {w v : Tree} (f : w.pos → v.pos) (Y : Test v.channel) : Test w.channel :=
  fun a => (Y a).submatrix (Prod.map f id) (Prod.map f id)

def leftOnly {w v : Tree} (Y : Test (w.pair v).channel) : Prop :=
  ∀ a (i : v.channel) j, Y a (Tree.snd i) j = 0 ∧ Y a j (Tree.snd i) = 0

/-- Cut transported with value. -/
def Value {w : Tree} {c : Col} (K : cut X w c)
    (g : Phase M w → Test w.channel → ℝ) : Prop :=
  s.reg w c K ∧ ∀ p Y, (s.d w c p).deg K Y = g p Y

structure Valid : Prop where
  size : len C X = 1
  common (w c p) : (s.d w c p).reg = s.reg w c
  closed (w c p) : (s.d w c p).Closed
  ax (w c p) : AX (s.d w c p) (β M) 0
  top (w c p) : (s.d w c p).deg ⊤ = 0
  nonpos (w c p) {K} : s.reg w c K → ∀ Y ∈ tests w.channel, (s.d w c p).deg K Y ≤ 0
  only (w c p) {K} : s.reg w c K →
    ∀ Y Y' : Test w.channel, Y 0 = Y' 0 → (s.d w c p).deg K Y = (s.d w c p).deg K Y'
  money (w c) {K} : s.reg w c K → ∃ g : M.Sq w.channel, g.IsHermitian ∧
    ∀ p x, (s.d w c p).deg K (probe 0 x) = M.eval g (M.square (Phase.probe p x))
  prod {w c d K L} : s.reg w c K → s.reg w d L →
    s.Value (c := c.plus d) (K.prod L)
      (fun p Y => (s.d w c p).deg K Y + (s.d w d p).deg L Y)
  factors {w c d} (K : cut X w c) (L : cut X w d) :
    s.reg w (c.plus d) (K.prod L) → s.reg w c K ∧ s.reg w d L
  diagonal (w : Tree) (c : Col) :
    s.Value (w := w) (c := c.plus c) (aid _).graph (fun _ _ => 0)
  swap {w} {c d : Col} {K} (e : c.pos ≃ d.pos) : s.reg w c K →
    s.Value ((Col.swap e _).hom.push K) (fun p Y => (s.d w c p).deg K Y)
  reindex {w v : Tree} {c K} (e : w.pos ≃ v.pos) : s.reg w c K →
    s.Value ((c.iso (Tree.reindex e _)).hom.push K)
      (fun p Y => (s.d w c (p ∘ e)).deg K (along e Y))
  cylinder {w} (v) {c K} : s.reg w c K →
    s.Value (cyl v K) (fun p Y => (s.d w c (p ∘ Sum.inl)).deg K (along Sum.inl Y))
  spectator {w} (v) {c K H} : s.reg w c K → s.reg w c H → K ≤ H →
    ∀ (p : Phase M (w.pair v)), ∀ Y ∈ tests (w.pair v).channel, leftOnly Y →
    ∀ t b : ℝ,
      (∀ Z ∈ Set.Icc K H, s.reg w c Z →
        (s.d w c (p ∘ Sum.inl)).deg Z (along Sum.inl Y) - t * rk Z ≤ b) →
      ∀ Z ∈ Set.Icc (cyl v K) (cyl v H), s.reg (w.pair v) c Z →
        (s.d (w.pair v) c p).deg Z Y - t * rk Z ≤ b

end Studio

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
