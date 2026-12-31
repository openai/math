module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubScalar
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal.Mesh
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Register
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.AfterChain
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Program.ReadRise

/-!
# Bounded variation

MS4 `transport`:169. One can also see ordinary convergence
of the double readouts by bounded variation. At **any fixed**
programs with batteries of length one (even if they don't meet
any criterion of reading a probe).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal x y M} {bank : Bank S} {i : x.ix} {j : y.ix}

public theorem Good.bounded_variation (h : d.Good bank)
    (p : Program (x.wire i)) (q : Program (y.wire j)) (hp : len S p.bat = 1)
    (hq : len S q.bat = 1) (ω : M) :
    let s (r : Finpartition ω) := len S (d.mask i j r).quot
    let a (r : Finpartition ω) := p.read q (len S) (d.mask i j r)
    (∀ r, 0 ≤ a r ∧ a r ≤ s r ∧ s r ≤ d.mass i j ω) ∧
      ∀ r t, t ≤ r → s r ≤ s t ∧ s r - a r ≤ s t - a t := by
  dsimp only
  constructor
  · intro r
    let σ : Scale S ℝ :=
      ⟨len S, fun B => len S B = 1, fun Z he => by rw [len_tObj, he, one_mul]⟩
    refine ⟨(len S).nonneg _, p.read_le q (σ := σ) hp hq _, ?_⟩
    rw [mask_codim]
    exact sub_nonneg.mp (h.deficit_nonneg ..)
  · intro r t le
    have (c : t.parts) : ∃ b : r.parts, (c : M) ≤ b := by
      obtain ⟨b, hb, cb⟩ := le c.prop
      exact ⟨⟨b, hb⟩, cb⟩
    choose f hf using this
    have eq := mask_pull h.toProper i j f hf
    constructor
    · rw [← eq]
      exact (le_add_of_nonneg_right ((len S).nonneg _)).trans_eq (Program.pull_add ..)
    · rw [sub_le_sub_iff, add_comm, ← sub_le_sub_iff]
      exact p.exact_rise q hp hq _ _ _ eq

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
