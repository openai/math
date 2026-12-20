module

public import OAI.NumberTheory.ShaFiniteness.Arch.Candidate
public import OAI.NumberTheory.ShaAV.SF.Arch.Interface
public import OAI.NumberTheory.ShaAV.SF.Arch.Flow
public import OAI.NumberTheory.ShaFiniteness.Direct.Simple

/- Modified from ShaFiniteness.Arch.DescentData; see also credits in ShaFiniteness. -/

/-!
# Data for the descent

`StartV` is the bounded-height input near the seed. `ComparatorV`
may have no height control whatsoever.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits Jets OAI.NumberTheory.HeckeWeil.AR ParamV

variable (u : ParamV)

@[money_unfold] def mistV := 1 / u.L ^ (1/4 : ℝ)
@[money_unfold] def tolV := 1 / u.P ^ (20 * A)

def fullV := tilt (rowsV u)
def halfV : Fin (rowsV u) → ℝ := (1/2 : ℝ) • fullV u

variable {u} [FlagTheory.{1}]
  {D : ActDataV u} {S : Square D.script}
  (t : Tape S) (m : Meter (F t.Cut))
  (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
  {M : Type} (l : LayoutV u M)

structure StartV (Y Y₀ : F t.Cut) : Prop where
  candidate : Candidate t m W.port Y₀
  close : dist Y₀ (clip Y (-C0) C0) ≤ mistV u
  spread_le : spread t.ht Y₀ ≤ fundV u s * mistV u ^ 2

variable [t.Register]

def blocksV := t.blocks W.coarseProbe

def TV (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) := warp (t.act (W.testO J l i β axis))

def stepV (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) :=
  (blocksV t W).step (fullV u) (TV t J W l i β axis)

def movementV (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut) (o : Fin (rowsV u) → ℝ) :=
  let H := (blocksV t W).add z o
  dist (TV t J W l i β axis H) H

structure ComparatorV (Y X : F t.Cut) : Prop where
  close : dist X (clip Y (-C0) C0) ≤ mistV u
  symm : Symmetric t l.y.bits X
  motion (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (hβ : ∀ x, |β x| ≤ u.r) :
    movementV t J W l i β axis X (halfV u) ≤ tolV u

def StepChargeV : Prop :=
  ∀ (i : Fin u.cap) (β : M → ℤ) (axis : Fin u.dim) (z : F t.Cut),
    SimpleOn {U | t.Small U} z → InCap (-C0) C0 z → (blocksV t W).Fits z →
      let z' := stepV t J W l i β axis z
      let R := (blocksV t W).flag (fullV u)
      spread t.ht z' ≤ spread t.ht z +
        fundV u s * (pair z' R - pair z R + tolV u)

end OAI.NumberTheory.ShaFiniteness.Arch
