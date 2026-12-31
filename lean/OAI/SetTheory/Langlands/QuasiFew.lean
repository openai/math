module

public import OAI.SetTheory.Langlands.Few
public import OAI.NumberTheory.Langlands.HideDefs

/-! From bounded-cardinality errors to quasi-loss. -/

public section

namespace OAI.SetTheory.Langlands

open Combinatorics.Langlands NumberTheory.Langlands

theorem Few.logSize_le {X A : Type*} {n : ℕ} {f : X → A} (h : Few n f) :
    logSize (Set.range f) ≤ Real.log n := log_nat_mono h.ncard_le

theorem FewAdd.quasiLoss_le {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {n : ℕ} {f : A → B} (h : FewAdd n f) :
    quasiLoss f ≤ Real.log n := by
  have he : {e | ∃ x y, f (x+y) - f x - f y = e} =
      Set.range (fun p : A × A => f (p.1+p.2) - f p.1 - f p.2) := by ext; simp
  rw [quasiLoss, he]
  exact Few.logSize_le h

end OAI.SetTheory.Langlands
