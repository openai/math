module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.OrderSale
public import OAI.NumberTheory.Langlands.FundamentalCurve.See
import OAI.NumberTheory.Langlands.AlignNormalize
import OAI.NumberTheory.Langlands.FundamentalCurve.SeeOps

/-!
# Link to the order system
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open Sites Forms Trop
variable [Points B.k] [AddCommGroup P] [Lattice P]
variable {m : Metering K}
variable {D : Display B.k} {o : Orders D P} {X : D.Test} {s : o.S}
variable {F : Panel K b X.base.unop} {d : Desk L ι J K b P}

@[expose] public def safeEval (d : Desk L ι J K b P) {A : CommAlgCat.{0} B.k}
    (F : Panel K b A) : A →ₐ[B.k] (J → K.R) :=
  AlgHom.pi fun j => F.eval (d.pose (d.pick j))

public structure Linked (d : Desk L ι J K b P) (m : Metering K)
    (o : Orders D P) (X : D.Test) (F : Panel K b X.base.unop) (s : o.S) : Prop where
  safe : Function.Injective (d.safeEval F)
  sale {x p} : d.m.sale x p → OrderSale o X s (d.safeEval F) x p
  covers (p) : (F.reading p).Sees ((o.patch s).on X) →
    ∀ n, ∃ j z, ∀ i, p n i = d.pose (d.pick j) i * z
  perp (z x) : K.s.rat x → m.perp (K.s.tr z x) = TimeGroup.scale z * m.perp x

@[expose] public def posedReading (d : Desk L ι J K b P)
    {A : CommAlgCat.{0} B.k} (F : Panel K b A) (j : ℕ → J) :=
  F.reading (fun n => d.pose (d.pick (j n)))

public lemma Linked.slim [NeZero n] (h : d.Linked m o X F s) (hm : m.Valid)
    {ε} {E : Trop B.k (o.O s X)}
    (he : ∀ j (h : (d.posedReading F j).Sees ((o.patch s).on X)),
      ((d.posedReading F j).see h).beta m.perp |E| ≤ ε) :
    F.Slim m ((o.patch s).on X) ε E := by
  intro p hp
  choose j z hj using h.covers p hp
  obtain ⟨hq, eq⟩ := normalize F hm h.perp p (fun n => d.pose (d.pick (j n))) z hj hp
  rw [eq]
  exact he j hq

omit [Points B.k] [AddCommGroup P] [Lattice P] in
public lemma cash_see {x} {u : o.O s X}
    (h : Cashes (d.safeEval F) (o.inc s X).hom x u)
    {j} (hj : (d.posedReading F j).Sees ((o.patch s).on X))
    (i) :
    x (j i) = ((d.posedReading F j).see hj).eval i u := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  apply (hb.map (((d.posedReading F j).see hj).eval i)).mul_right_cancel
  rw [← map_mul, hu]
  erw [Reading.see_inc, Reading.see_inc]
  exact congrFun hx (j i)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
