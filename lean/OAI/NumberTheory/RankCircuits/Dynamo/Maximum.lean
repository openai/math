module
public import OAI.NumberTheory.RankCircuits.Dynamo.Weights
public import OAI.NumberTheory.RankCircuits.Flags.Covered

/-!
Maximum principle for absorbing networks. No induction over external
claims: test where a legal scalar observable attains its maximum.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally

variable {I : Obj} {g : Scale}

theorem residue_max [Testable I] (f : I → g.R) (l : Legal f) (ne : Nonempty I) :
    ∃ i, ∀ j, f j ≤ f i := by
  obtain ⟨x,_,h⟩ := (Covered.internal I I ne).max (fun _ => f) (by legal)
  exact ⟨_,h ne.some⟩

/-- Scalar maximum principle with drift. Here inputs and budget are legal,
but the averaging steps themselves may be completely external. -/
theorem absorb [Testable I]
    (f b : I → g.R) (lf : Legal f) (lb : Legal b)
    (ε : g.R) (step : ∀ i,
      0 ≤ b i ∧
      (f i ≤ b i * ε ∨ ∃ (w : Weights) (u : Pin → I),
        w.E (fun p => b (u p)) + 1 ≤ b i ∧
        f i ≤ w.E (fun p => f (u p)) + ε)) (e : 0 ≤ ε) (i : I) :
    f i ≤ b i * ε := by
  have p j := (step j).1
  let ratio j := (f j - b j * ε) / (b j + 1)
  have : Legal ratio := by
    unfold ratio
    simp only [div_eq_mul_inv]
    exact (show Legal (fun j => (f j - b j * ε) * Scale.invNZ (b j + 1) (by cash [p j]))
      from by legal)
  obtain ⟨j,h⟩ := residue_max ratio this ⟨i⟩
  let k := ratio j
  change ∀ a, (f a - b a * ε) / (b a + 1) ≤ k at h
  have ub a : f a ≤ b a * ε + k * (b a + 1) := by cash -zeta [h a, p a]
  by_contra! bad
  have : 0 < k := by cash -zeta [ub i, p i]
  have eq : f j = b j * ε + k * (b j + 1) := by cash only [p j]
  rcases (step j).2 with small|⟨w,u,drift,s⟩
  · cash -zeta [p j]
  have : w.E (fun p => f (u p)) ≤ w.E (fun p => b (u p)) * ε +
      k * (w.E (fun p => b (u p)) + 1) := by
    focus_sum; intro p; exact ub _
  cash -zeta

end OAI.NumberTheory.RankCircuits.Dynamo
