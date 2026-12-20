module
public import OAI.NumberTheory.ShaAV.Seed.Volume.API
public import OAI.NumberTheory.ShaAV.AG.CI.Theory
public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Torus.API

import OAI.NumberTheory.ShaAV.Seed.Volume.Height
import OAI.NumberTheory.ShaAV.Seed.Volume.Cost
import OAI.NumberTheory.ShaAV.Seed.SecDim


namespace SAV.Volume

open Module

variable [NNData] [CI.Theory]

private lemma parameters [NNTheory] (X : AV) [X.Standard] :
    Nonempty (Parameters X) := by
  obtain ⟨r, _, hci⟩ := CI.Theory.bound X
  obtain ⟨C, _, hc⟩ := X.finrank_sec_bounds
  let t : Set ℝ := {(1 + r : ℝ), OAI.NumberTheory.ShaFiniteness.asum (fun w => Real.log (X.slack w)),
    (4 * X.e : ℝ), (X.g : ℝ), (Fintype.card X.ι : ℝ), C * (1 + r)^X.g}
  have ht : t.Finite := by simp [t]
  obtain ⟨U, hu⟩ := ht.bddAbove
  refine ⟨⟨r, U, hci, hu (by simp [t]), hu (by simp [t]), hu (by simp [t]),
    hu (by simp [t]), hu (by simp [t]), ?_⟩⟩
  intro n l hn hl
  apply (hc n (l + l*r) hn (by positivity)).2.trans
  rw [show n^2 * (l + l*r) = (1+r) * (n^2*l) by ring,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu (by simp [t])) (by positivity)

variable [MetricKit] [TorusKit]

private lemma Data.report {X : AV} [X.Standard] [X.Algebraic] (s : Data X) :
    Report X (1000 * s.U^2) s.A s.K s.d s.l s.H s.f :=
  ⟨s.finite, s.nonempty, s.card, fun hx => s.orbit hx, fun hx => s.smooth hx,
    fun hx => s.rat hx, s.height, fun hx _ => s.cost hx⟩

public instance instanceTheory [NNTheory] : Theory where
  exists_bound X _ _ := by
    obtain ⟨p⟩ := parameters X
    refine ⟨1000 * p.U^2,
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ p.one_le), ?_⟩
    intro F nfF A K nfK le modest smooth act act_eq n l H f hn hl hH sp hf tr
    let s : Data X :=
      ⟨p, F, A, K, le, modest, smooth, act, act_eq, n, l, H, f, hn, hl, hH, sp, hf, tr⟩
    exact s.report

end SAV.Volume
