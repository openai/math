module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Placement
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StructuralAPI
public import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
public import OAI.NumberTheory.Langlands.EN.Direction
import OAI.NumberTheory.Langlands.EN.HeatOps

/-!
# Forecasting detector price by panel

Quantitative transfer lemmas for a cooling direction on the target
message with unused coordinates, possibly extending the message
space further. One error term suffices whenever detector speed
obeys log-size bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN
open Lab

variable {H : Geo finiteKit} {w T r : ℝ} {M P Q : Lab finiteKit}
  {b : Budget}

namespace Price

def error (b : Budget) :=
  Snapshot.lenError b + b.L ^ 4 * Snapshot.radius b

lemma tiny [RealAPI] [ThermalAPI] : Budget.Tiny error :=
  Snapshot.tiny_lenError.add (Snapshot.tiny_radius.mul_left (Budget.tame_pow _))

/-- Given a forecast of a compressed state (metric and lon),
forecast the price too. -/
lemma estimate (g : Good H w)
    (z y : State H M)
    (near : dist z y ≤ Snapshot.radius b * T * √w)
    (len : |lon y - r| ≤ Snapshot.lenError b * T * w)
    (q : Piece M Q) (size : Real.log (Nat.card Q) ≤ b.L ^ 8) :
    |(coolDir H q).busemann 0 z - (r + entropy q.compl y)| ≤ error b * T * w := by
  have hw := g.pos.le
  have speed : dist (coolDir H q) 0 ≤ √w * b.L ^ 4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [coolDir_speed_sq, g.rate, mul_pow, Real.sq_sqrt hw, ← pow_mul]
    gcongr
  have lip := ((coolDir H q).abs_busemann z y).trans
    (mul_le_mul near speed dist_nonneg (dist_nonneg.trans near))
  rw [← (coolDir H q).busemann_sub 0, busemann_coolDir (x := y),
    show _ * √w * (√w * b.L ^ 4) = b.L ^ 4 * Snapshot.radius b * T * w by
      linear_combination b.L ^ 4 * Snapshot.radius b * T * Real.sq_sqrt hw] at lip
  rw [abs_le] at lip len ⊢
  unfold error
  constructor <;> linarith

def extend (q : Piece (M.prod P) Q) (P' : Lab finiteKit) :
    Piece ((M.prod P').prod P) Q :=
  ⟨q.rest.prod P', (Gate.swap23 ..).trans
    ((q.coord.prod (.refl _)).trans (.assoc ..))⟩

lemma extend_residual (q : Piece (M.prod P) Q) (P' : Lab finiteKit) (v) :
    (extend q P').compl v = ((q.compl (v.1.1, v.2), v.1.2) : q.rest.prod P') := rfl

lemma extend_price (q : Piece (M.prod P) Q) (P' : Lab finiteKit) (x : State H M) :
    (coolDir H (extend q P')).busemann 0 ((x ⊗ₑ 0) ⊗ₑ 0) =
    (coolDir H q).busemann 0 (x ⊗ₑ 0) := by
  have flip : push (.swap23 M P P') ((x ⊗ₑ 0) ⊗ₑ 0) = (x ⊗ₑ 0) ⊗ₑ 0 := by
    rw [Gate.swap23, push_trans, push_trans, push_swap, push_assoc_symm,
      push_prod, push_swap, push_refl]
  rw [busemann_coolDir, busemann_coolDir, ← flip, lon_push,
    entropy_push_of _ (q.compl.prod (.all P')) _ (fun _ _ => Iff.rfl),
    entropy_prod, lon_tens, lon_zero, entropy_zero]
  ring

end Price

variable {ι B : Type} [Fintype ι] [AddCommGroup B] [Subsingleton B]
  {D : ALab finiteKit} {p : PatchKit ι B M}
  {a : Backdrop p D} {Λ : Lab finiteKit} {c : a.Cast Λ}

namespace Backdrop.Placement

variable [RealAPI] [ReadAPI] [ThermalAPI] [ReadingComparisonResults] [StructuralAPI]
  (t : Placement c) {x : State H D.lab}
  (g : Good H w) (cap : Caps D x 0 T)
include g cap

lemma forecast :
    dist (compress p.m a.J T x ⊗ₑ 0) (t.panel.target a.mark T x) ≤
        Snapshot.radius p.b * T * √w ∧
    |lon (t.panel.target a.mark T x) - calLen w p.m a.J T x| ≤
        Snapshot.lenError p.b * T * w := by
  have ok : OK w p.m a.J T x := ⟨g, p.msg.valid, a.pm.mark, cap⟩
  rw [← (ok.structural.pad t.P).2.1]
  exact ⟨t.accurate.near_target g cap, t.accurate.length g cap⟩

lemma price (q : Piece (M.prod t.P) Q) (size : Real.log (Nat.card Q) ≤ p.b.L ^ 8) :
    |(coolDir H q).busemann 0 (compress p.m a.J T x ⊗ₑ 0) -
      (calLen w p.m a.J T x + entropy q.compl (t.panel.target a.mark T x))| ≤
      Price.error p.b * T * w :=
  Price.estimate g _ _ (t.forecast g cap).1 (t.forecast g cap).2 _ size

lemma price_other (q : Piece (M.prod P) Q) (size : Real.log (Nat.card Q) ≤ p.b.L ^ 8) :
    |(coolDir H q).busemann 0 (compress p.m a.J T x ⊗ₑ 0) -
      (calLen w p.m a.J T x +
        entropy (Price.extend q t.P).compl (t.panel.target a.mark T x ⊗ₑ 0))| ≤
      Price.error p.b * T * w := by
  rw [← Price.extend_price q t.P]
  refine Price.estimate g _ _ ?_ ?_ _ size
  · rw [dist_tens_tens_right]
    exact (t.forecast g cap).1
  · rw [lon_tens, lon_zero, add_zero]
    exact (t.forecast g cap).2

end Backdrop.Placement
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
