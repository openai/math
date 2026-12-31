module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Model
public import OAI.NumberTheory.Langlands.LMS.Signals

/-!
# Raw representatives for split tests

Finite single-site presentations, integer coordinates and real weights.
No dependence on the depth or tags: useful when bounding coefficient
heights at a fixed replica count.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Tensor Bose Matrix

structure Patch (I : Type) where
  idx : Type
  [finite : Finite idx]
  v : idx → I → ℤ
  w : idx → I → ℤ
  wt : idx → ℝ

attribute [instance] Patch.finite

namespace Patch

variable {I J : Type} (x : Patch I) (y : Patch J) (K : Type) [Field K]

def dn : Sheet Space (I → K) :=
  .mk (.single 0 x.wt) (fun j i => x.v j i)

def up : Sheet Space (I → K) :=
  .mk (.single 0 (-x.wt)) (fun j i => x.w j i)

open Classical in
def zero (I : Type) [Finite I] : Patch I where
  idx := I
  v j i := if i = j then 1 else 0
  w j i := if i = j then 1 else 0
  wt := 0

def shift (c : ℝ) : Patch I :=
  { x with wt := fun j => x.wt j + c }

def sum : Patch (I ⊕ J) where
  idx := x.idx ⊕ y.idx
  v := Sum.elim (fun j => Sum.elim (x.v j) 0) (fun j => Sum.elim 0 (y.v j))
  w := Sum.elim (fun j => Sum.elim (x.w j) 0) (fun j => Sum.elim 0 (y.w j))
  wt := Sum.elim x.wt y.wt

def act [Fintype I] (M : Matrix J I ℤ) (N : Matrix I J ℤ) : Patch J where
  idx := x.idx
  v j := M.mulVec (x.v j)
  w j := Nᵀ.mulVec (x.w j)
  wt := x.wt

end Patch

def patch (n : ℕ) : ∀ {A : Row Wires}, LMS.Test A → Patch (A.Raw n)
  | _, .zero _ => .zero _
  | _, .shift x c => (patch n x).shift (zoom n * c)
  | _, .sum _ x y => (patch n x).sum (patch n y)
  | _, .act e x => (patch n x).act (e.hom.wireMat n) (e.inv.wireMat n)

variable {K : Type} [Field K]

def Thermal.test (T : Thermal K) {A} (m : LMS.Test A) : T.Raw A where
  dn i _ := (patch i.n m).dn K
  up i _ := (patch i.n m).up K

/-- API assumption. -/
class SplitAPI : Prop where
  good_test : ∀ {K} [Field K] (T : Thermal K) {A} (m : LMS.Test A), (T.test m).Good
  pt_test : ∀ {K} [Field K] {T : Thermal K} (M : Model T) {A} (m : LMS.Test A),
    M.pt (T.test m) = m.eval M.sys

alias Thermal.good_test := SplitAPI.good_test
alias Model.pt_test := SplitAPI.pt_test

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
