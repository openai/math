module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.Recording.FlexExtension
public import OAI.NumberTheory.Langlands.Fock.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee.Stock
import OAI.NumberTheory.Langlands.Serre.Tensor
import OAI.NumberTheory.Langlands.Serre.Quo.QLinear
import OAI.NumberTheory.Langlands.SerreLength
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-! # Realize auditorium's passive category -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee

open CategoryTheory.Langlands

open Recording Fock Filter
open scoped Ac

variable {C M : Ac.{0}} [Abel C] [Tensor C] [TensorExact C] [QLinear C] [Abel M]
variable [Serre.Available.{0}]

private lemma faithful (A : Auditorium C M) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D)
      (_ : TensorMeasured D) (_ : QLinear D)
      (f : TFun C D), f.Exact ∧ ∀ X, len D (f X) = A.r X := by
  let Q := A.r.serre.quo
  have h : A.r.serre.Monoidal := by
    refine Q.monoidal_of_exact (fun X Y (y : A.r Y = 0) => ?_)
    change A.r (X ⊗ₒ Y) = 0
    rw [A.r_mul, y, mul_zero]
  let := Q.tensor h
  let : Measured Q.cat :=
    ⟨_, Q.length_faithful A.r (fun _ => id) (fun _ => id)⟩
  have ht : TensorExact Q.cat := Q.tensorExact h
  have hm : TensorMeasured Q.cat :=
    ⟨fun X Y => A.r_mul (Q.repr X) (Q.repr Y), A.r_unit⟩
  exact ⟨Q.cat,_,_,_,hm,inferInstance,Q.tFun h,Q.exact,fun _ => rfl⟩

variable {E T N : Ac.{0}} [Abel E] [Abel T] [Abel N] [Measured N] [LengthComplete N]
  {σ : Type} {d : Duo E T σ} {A : Auditorium C M}

lemma realize [HasFlexExtension] (w : Duet d A)
    (tiny : ∃ X, 0 < d.rankE X ∧ d.rankE X < 1)
    {g : AF N E} {k H : ℝ} (hk : 0 < k) (hg : g.Exact)
    (hr : ∀ X, d.rankE (g X) = k * len N X)
    (hH : 0 ≤ H)
    (seed : ∀ᶠ b in atTop, ReadPerm N (Places b) (Sectors b) b H) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Tensor D) (_ : Measured D)
      (_ : TensorMeasured D) (_ : QLinear D) (_ : Flex D) (_ : LengthComplete D)
      (f : TFun C D),
      f.Exact ∧ (∀ X, len D (f X) = A.r X) ∧ (∀ᶠ b in atTop, Stock f.toAF b H) := by
  obtain ⟨Q,_,_,_,_,_,p,ep,lp⟩ := faithful A
  obtain ⟨X,hx⟩ := tiny
  obtain ⟨D,_,_,_,m,u,l,x,q,lq⟩ := HasFlexExtension.extend (C := Q)
    ⟨p (w.left X), by rw [lp,w.left_rank]; exact hx⟩
  refine ⟨D,_,_,_,m,u,x,l,p.seq q,ep.seq lq.exact,fun _ => (lq.len_eq _).trans (lp _),?_⟩
  filter_upwards [seed] with b hb
  exact stock (ep.seq lq.exact) ⟨(hg.seq w.left_exact).seq (ep.seq lq.exact),fun Y =>
    (lq.len_eq _).trans ((lp _).trans ((w.left_rank _).trans (hr _))),hk.le⟩ hk hH hb

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Matinee
