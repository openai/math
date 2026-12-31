module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.ThreadRaw
public import OAI.NumberTheory.Langlands.Tensor.Sheet.Fork

/-! # Operations on raw presentations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Matrix Bose Tensor

variable {K : Type} [Field K] {I J : Type}

open WeightMonodromy.Thread in
def Mor.wireOver {X Y : Wires} (f : Mor X Y) (K : Type) [Field K] (n : ℕ) :
    Matrix (Y.Raw n) (X.Raw n) K :=
  (f.wireMat n).map (Int.castRingHom K)

namespace WeightMonodromy.Thread

def vprod (v : I → K) (w : J → K) : I × J → K :=
  fun ij => v ij.1 * w ij.2

def forkSum (s : Finset Space) (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) :
    Sheet Space (I ⊕ J → K) :=
  .fork s (x.map fun v => Sum.elim v 0) (y.map fun w => Sum.elim 0 w)

namespace Thermal.Raw

variable {T : Thermal K} {A B : Row Wires}

/-- Scalar shift. -/
def shift (x : T.Raw A) (c : ℝ) : T.Raw A where
  dn i t := (x.dn i t).shift (i.s * c)
  up i t := (x.up i t).shift (-(i.s * c))

set_option backward.isDefEq.respectTransparency.types false in
/-- Change basis on both ends. -/
def act (e : A.Iso B) (x : T.Raw A) : T.Raw B where
  dn i t := (x.dn i t).map (e.hom.wireOver K i.n).mulVec
  up i t := (x.up i t).map (e.inv.wireOver K i.n)ᵀ.mulVec

/-- Tensor. -/
def mul (x : T.Raw A) (y : T.Raw B) : T.Raw (A * B) where
  dn i t := (x.dn i t).zipWith (y.dn i t) vprod
  up i t := (x.up i t).zipWith (y.up i t) vprod

/-- Sum, tagging on all the universal sites at each end. -/
def sum (h : A.Same B) (x : T.Raw A) (y : T.Raw B) : T.Raw h.sum where
  dn i t := forkSum i.sites (x.dn i t) (y.dn i t)
  up i t := forkSum i.sites (x.up i t) (y.up i t)

end Thermal.Raw
end WeightMonodromy.Thread
end OAI.NumberTheory.Langlands
