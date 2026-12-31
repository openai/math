module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Book
public import OAI.NumberTheory.Langlands.DeskRun
public import OAI.NumberTheory.Langlands.Recording.Wire
public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Width obstruction for one cube record

A positive response simultaneously at all corners of a cube cannot coexist with a width
lower bound on all repeated readings. See `WidthBound`. This is the case of P4
`readings:width` needed in our proof, up to choices of constants, parameters and budgets.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open Recording

/-- Each left position knows its row's corner; repeats see the same corner. -/
@[instance_reducible]
def Reader.script {C M : Ac.{0}} [Tensor C] {W : Backstage C M} {I J L : Type}
    (P : Reader W J L) (K : Type) (ξ : I → J → Bool) : Script W (I × K) L where
  left ik := P.left (ξ ik.1)
  right := P.right
  page ik := P.page (ξ ik.1)

lemma Reader.ready_script {C M : Ac.{0}} [Tensor C] {W : Backstage C M} {I J L : Type}
    [Finite L] [LinearOrder L] [Abel M] (P : Reader W J L) (K : Type) (ξ : I → J → Bool)
    (h : P.Ready) : (P.script K ξ).Ready :=
  fun ik => h (ξ ik.1)

/-- The row-count width charge. -/
def target {I S : Type} [Fintype I] (R : ℝ) (π : S → Equiv.Perm I) (m : I → I → ℝ) (s : S) :
    ℝ := (∑ i, m i (π s i)) / √R

/-- Match the `Fintype` on the answer space used via `LinearOrder` (use locally if needed). -/
abbrev slotDec {I K : Type} [LinearOrder (I × K)] : DecidableEq (I × K) :=
  LinearOrder.toDecidableEq

/-- Width bound. The output sum is the chance average in `HasDeskWidth.bound`. -/
structure WidthBound : Prop where
  bound
    {C M D : Ac.{0}} [Tensor C] [Abel C] [TensorExact C] [Abel M]
    [Tensor D] [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D] [QLinear D]
    {W : Backstage C M} {f : TFun C D} {r : C → ℝ}
    {I K J L S : Type}
    [Fintype I] [Fintype K] [LinearOrder (I × K)]
    [Fintype J] [Fintype L] [LinearOrder L] [Finite S]
    {q : Params} {B : Book M J L} {t : Tally L} {P : Reader W J L}
    {X : S → C} {π : S → Equiv.Perm I}
    {F : Score (Sb (bipro fun s => f (X s)))}
    {m : I → I → ℝ}
    (hw : W.Good) (hf : f.Exact) (hr : ∀ x, len D (f x) = r x)
    (hq : q.Valid) (hδ : q.Tiny (Fintype.card J))
    (hI : q.R = Fintype.card I) (hK : q.K = Fintype.card K)
    (hb : B.Valid W r q.H q.δ) (ht : t.Fits q)
    (hp : P.Valid r B t q.H q.S)
    (hX : 0 < len D (bipro fun s => f (X s)))
    (hrange : F.InRange (-√q.R) (√q.R))
    (hlift : ∀ u, ∃ x, f.biproCut x = F.ge u)
    (hloss : EventLoss F π 1)
    (hm : ∀ i j, |m i j| = 1)
    (hu : (Score.charge (fun s => f (X s)) (target q.R π m)).nd2 0 ≤ q.H) :
    ∃ ξ : I → J → Bool,
      let R := (P.script K ξ).desk
      let p := fun s => (π s).prodCongr (Equiv.refl K)
      ∑ l, (∏ i, len D (f (R.cell l i)) / len D (f (R.pair i))) *
        (R.run f p F l).width (target q.R π m) < √q.R / q.H

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
