module

public import OAI.NumberTheory.ShaFiniteness.Arch.Candidate
public import OAI.NumberTheory.ShaFiniteness.Arch.Flow
public import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/-!
# Data for the descent

`Start` is the bounded-height input near the seed. `Comparator`
may have no height control whatsoever.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC Jets OAI.NumberTheory.HeckeWeil.AR Param

variable (u : Param)

@[money_unfold] def mist := 1 / u.L ^ (1/4 : ℝ)
@[money_unfold] def tol := 1 / u.P ^ (20 * A)

def full := tilt (rows u)
def half : Fin (rows u) → ℝ := (1/2 : ℝ) • full u

variable {u} [FlagTheory.{1}]
  {E : Geo} {D : ActData E u} {S : Square D.script}
  (t : Tape S) (m : Meter (F t.Cut))
  (J : ArchKit D.arena) {s : ℝ} (W : Workshop D s)
  {M : Type} (l : Layout u M)

structure Start (Y Y₀ : F t.Cut) : Prop where
  candidate : Candidate t m W.port Y₀
  close : dist Y₀ (clip Y (-C0) C0) ≤ mist u
  spread_le : spread t.ht Y₀ ≤ fund u s * mist u ^ 2

variable [t.Register]

def blocks := t.blocks W.coarseProbe

def T (i : Fin u.cap) (β : M → ℤ) := warp (t.act (W.testO J l i β))

def step (i : Fin u.cap) (β : M → ℤ) :=
  (blocks t W).step (full u) (T t J W l i β)

def movement (i : Fin u.cap) (β : M → ℤ) (z : F t.Cut) (o : Fin (rows u) → ℝ) :=
  let H := (blocks t W).add z o
  dist (T t J W l i β H) H

structure Comparator (Y X : F t.Cut) : Prop where
  close : dist X (clip Y (-C0) C0) ≤ mist u
  symm : Symmetric t l.y.bits X
  motion (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) :
    movement t J W l i β X (half u) ≤ tol u

def StepCharge : Prop :=
  ∀ (i : Fin u.cap) (β : M → ℤ) (z : F t.Cut),
    SimpleOn {U | t.Small U} z → InCap (-C0) C0 z → (blocks t W).Fits z →
      let z' := step t J W l i β z
      let R := (blocks t W).flag (full u)
      spread t.ht z' ≤ spread t.ht z +
        fund u s * (pair z' R - pair z R + tol u)

end OAI.NumberTheory.ShaFiniteness.Arch
