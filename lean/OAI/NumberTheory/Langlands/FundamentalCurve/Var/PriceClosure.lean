module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Price
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Joint

/-!
# Independence by comparison with the unit query
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Voice.Audible
variable [SurfaceTheorem] {V : Voice D} (v : V.Audible)
include v

private lemma key_price {p : V.Air .leaf} (hp : V.live p = true) (hc : V.col p = M.eye _)
    (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    {X z w} (hx : D.Legal (m.plus .leaf) (M.attach X z w))
    {i : (m.plus .leaf).Emb n} (hi : D.At i (M.attach X z w)) (t : ℝ) :
    V.price X z t J = V.tune i p t J := by
  have q : (M.attach X z w).toBlocks₁₂ * V.col p = z := by rw [hc, M.mul_eye]; rfl
  have e : ∃ u, ∃ A Y, ∃ p : V.Air A,
      D.Legal (m.plus A) Y ∧ Y.toBlocks₁₁ = X ∧ Y.toBlocks₁₂ * V.col p = z ∧
      ∃ n, ∃ j : (m.plus A).Emb n, D.At j Y ∧ V.tune j p t J = u :=
    ⟨_, _, _, p, hx, rfl, q, _, i, hi, rfl⟩
  obtain ⟨_, _, g, hy, a, b, _, _, hj, eq⟩ := Classical.epsilon_spec e
  have hl : M.eye _ * V.col p = M.eye _ := by rw [M.eye_mul, hc]
  exact eq.symm.trans (v.compare_key hp hl g J ht hy hj hx hi a (b.trans q.symm) _)

private lemma priced : V.Priced := by
  obtain ⟨p, hp, hc⟩ := v.key
  have hl : M.eye _ * V.col p = M.eye _ := by rw [M.eye_mul, hc]
  constructor
  · intro m E J A Y g t n i ht hy hi
    obtain ⟨_, hx⟩ := (hy.plus_left.eventually_plus (A := Shape.leaf) (Y.toBlocks₁₂ * V.col g)).exists
    obtain ⟨_, _, hj⟩ := hx.exists_at
    rw [v.key_price hp hc J ht hx hj]
    exact (v.compare_key hp hl g J ht hy hi hx hj rfl (by rw [hc, M.mul_eye]; rfl) t).symm
  · intro m E J X Y z w t s C ht hx _ h r
    obtain ⟨a, g⟩ := (hx.eventually_plus (A := Shape.leaf) z).exists
    let b := a • M.eye Unit
    have q : M.PSD (M.attach Y w (b + C) - M.attach X z b) := by
      rw [← M.attach_sub, add_sub_cancel_left]; exact h
    have g' := g.mono q
    obtain ⟨_, _, hi⟩ := g.exists_at
    obtain ⟨_, _, hj⟩ := g'.exists_at
    rw [v.key_price hp hc J ht g hi, v.key_price hp hc J ht g' hj]
    refine v.tune_drop hp J ht g hi g' hj q ?_
    rw [hc, M.var_eye, M.var_eye]
    change t + M.rent b = s + M.rent (b+C)
    rw [M.rent_add, ← r]
    ring

end Voice.Audible

theorem priceClosure [SurfaceTheorem] : PriceTheorem :=
  ⟨fun v => Voice.Audible.priced v⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
