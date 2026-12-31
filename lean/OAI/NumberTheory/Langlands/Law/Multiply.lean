module

public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.CategoryTheory.Langlands.ArrowRank
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Single-pair tests and scaling of actions -/

public section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands

open scoped Ac

variable {A C : Ac.{0}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  [Calc] {L : TLaw C A} {S : ActionA C A} {X Y : C} {a b : A}

theorem Realizable.one (h : Realizable L) (f : Mor X Y) (g : Mor a b) :
    L (.one f g) = L.rk f * (len A).rk g := by
  obtain ⟨B, _, _, _, _, j, F, hj, rfl⟩ := Calc.represent h
  rw [observe_rk, observe_single, rk_tensor_map, hj.rk_eq]

theorem Compatible.rk_map (h : Compatible S L) (f : Mor X Y) (g : Mor a b) :
    L.rk (S.map f g) = L.rk f * (len A).rk g := by
  rw [← h.realizable.one, h.balanced, Test.pair_one]
  rfl

theorem Compatible.mass_mul (h : Compatible S L) (x : C) (a : A) :
    L.mass (S x a) = L.mass x * len A a := by
  simpa [TLaw.mass] using h.rk_map (aid x) (aid a)

end OAI.NumberTheory.Langlands.Law
