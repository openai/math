module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Ray
public import OAI.ArithmeticGeometry.Langlands.Pack.Prime
public import OAI.ArithmeticGeometry.Langlands.Pack.Box

/-!
# Distant witness (interface)

At low slots, hide the same word `V` by shifts `u` in a box.
If the box has low expansion for a much wider range of
frequencies than the one used in local packing,
then one has a distant witness for positive norm of the center.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Real

variable {M : Mission}

/-- Column-pixel hiding. Allow specifying the side for convenience
in recipe arguments; intended use is low only. -/
def Stage.veil (L : Stage M) (s : Side) (b : Band) (amp : ℝ) {n : ℕ} [NeZero n]
    {V A : Alphabet} (p : Port (V.prod (torus M.r n)) A)
    (u : V → ℝ) : (L.slot s b).Flag A :=
  (L.slot s b).run p ((L.pix s b).paint L.F fun i =>
    L.tag (Stage.hide V n (L.dir s b M.d i) u) (-amp))

variable [Scope]

/-- Far control. `T` is the local time scale: low recipe sits at
times O(T). `S` is the far cutoff. `prec` is the grid precision
(can be shallower than world precision `P`). -/
structure Distant (L : ∀ [Tick], Stage M)
    (P T S prec cost amp : ∀ [Tick], ℝ)
    (W : ∀ [Tick], Pack.Box ℝ) : Prop extends World L P where
  big : Huge (glim T)
  far : Huge (glim S)
  room : glim T ≺ₙ glim S
  many : Huge (glim W.m)
  grid : Often (W.Valid ∧ W.m ≤ prec ∧ prec ≤ P ∧ 0 ≤ amp)
  level : Limited (glim (amp^2 * W.m))
  fine : Moderate (glim T).exp (glim (amp^2 * prec))
  time : Infinitesimal (glim (amp^2 * S))
  err : Infinitesimal (glim (amp^2 * W.err))
  loss : Infinitesimal (glim (amp^2 * cost))
  small : Often (∀ p ∈ Pack.band 0 S,
    W.Small prec cost (M.value M.d p 1) W.carrier)

/-- A box-pad strength test. a bounds hidden entropy from below,
b bounds coarse entropy plus hidden entropy from above. -/
structure Stake (M : Mission)
    (amp : ∀ [Tick], ℝ) (W : ∀ [Tick], Pack.Box ℝ)
    {V : ∀ [Tick], Alphabet} (u : ∀ [Tick], V → ℝ)
    (a b : ℝ) : Prop where
  shifts : Often (∀ v, u v ∈ W.pts)
  pos : 0 < a
  cash : 0 < b
  prize : Often (a ≤ amp^2 * log (Nat.card V))
  budget : Often (amp^2 * ((M.r + 1 : ℝ) * W.m + log (Nat.card V)) ≤ b)

/-- Center strength conclusion. -/
def Deposit (L : ∀ [Tick], Stage M)
    (T amp : ∀ [Tick], ℝ) {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n]
    {V A : ∀ [Tick], Alphabet}
    (p : ∀ [Tick], Port (V.prod (torus M.r n)) A)
    (u : ∀ [Tick], V → ℝ) (a b : ℝ) : Prop :=
  ∀ [Clock], Moderate (glim T).exp rate →
  ∀ {r : ∀ [Tick], Recipe L.toMill A} {z : ∀ [Tick], L.F.board.Flag A},
    Recipe.Ready r → Steam r z →
    Often (r.side = .low) →
    (glim (log r.m) ≼ₙ glim T) →
    (∀ i : ∀ [Tick], r.row, glim (r.band i).t ≼ₙ glim T) →
    (∀ i : ∀ [Tick], r.cell, Infinitesimal (glim
      (dist (r.x i) (L.veil r.side (r.band i.1) amp p u)))) →
    uf.std (a^2 / (8*b)) ≤ dot z z

/-- Far witness theorem, case needed for local packing. -/
class FarAPI : Prop where
  mesh [Scope] {M : Mission}
    {L : ∀ [Tick], Stage M}
    {P T S prec cost amp : ∀ [Tick], ℝ} {W : ∀ [Tick], Pack.Box ℝ}
    (h : Distant L P T S prec cost amp W)
    (m : Often (L.Mesh P)) (e : Moderate (glim T).exp (glim P)) :
    ∃ (n : ∀ [Tick], ℕ) (_ : ∀ [Tick], NeZero n),
      Often (prec ≤ log n ∧ log n ≤ prec + 1) ∧
      ∀ {V A : ∀ [Tick], Alphabet} {u : ∀ [Tick], V → ℝ} {a b : ℝ},
        Stake M amp W u a b →
        ∀ p : ∀ [Tick], Port (V.prod (torus M.r n)) A,
          Deposit L T amp p u a b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
