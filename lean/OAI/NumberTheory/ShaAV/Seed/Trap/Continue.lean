module

public import OAI.NumberTheory.ShaAV.Metric.Sup
public import OAI.NumberTheory.ShaAV.Seed.Trap.Graph
import OAI.NumberTheory.ShaAV.Seed.Trap.Approx
import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Transfer of polynomial relations

Suppose we 'continue' integral (at some nonarchimedean absolute value) tuples so that
any integral polynomial relation on an input tuple holds up to some precision on the
integral output tuple. For a fixed system of polynomial equations over a fixed number field,
a sufficiently precise such continuation ensures that if a tuple solves the system,
the continued tuple is very close to another solution. This is uniform over all places
of the number field extending any finite prime, via `approx_zero`.

Thus, in particular, we can transfer a graph triple (two points and their sum) in
maximal projective frames, getting another graph triple, provided also that the
continued tuples are still primitive.
-/

namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPolynomial

variable {ι σ : Type} {F : Amb}

/-- All integral relations over F hold up to error ε on a new tuple. -/
@[expose] public def Respects (F : Amb) (w : World) (ε : ℝ) (z z' : σ → ℂ) : Prop :=
  ∀ p : MvPolynomial σ ℂ, (∀ d, p.coeff d ∈ F) → (∀ d, w.v (p.coeff d) ≤ 1) →
    p.eval z = 0 → w.v (p.eval z') ≤ ε

private theorem Respects.bound {w : World} {ε B : ℝ} {z z' : σ → ℂ}
    (h : Respects F w ε z z') (hε : 0 < ε) (hB : 0 < B)
    (p : MvPolynomial σ ℂ) (hp : ∀ d, p.coeff d ∈ F)
    (hb : ∀ d ∈ p.support, w.v (p.coeff d) ≤ B) (hz : p.eval z = 0) :
    w.v (p.eval z') ≤ ε * B := by
  by_cases h0 : p = 0
  · rw [h0, map_zero, map_zero]
    exact (mul_pos hε hB).le
  obtain ⟨m, hm, hmax⟩ := p.support.exists_max_image (fun d => w.v (p.coeff d))
    (support_nonempty.mpr h0)
  have pos : 0 < w.v (p.coeff m) := w.v.pos (mem_support_iff.mp hm)
  have he := h (C (p.coeff m)⁻¹ * p) (by
    intro d
    rw [coeff_C_mul]
    exact F.mul_mem (F.inv_mem (hp m)) (hp d)) (by
      intro d
      rw [coeff_C_mul]
      by_cases hd : p.coeff d = 0
      · simp [hd]
      mist only [pos, hmax d (mem_support_iff.mpr hd)]) (by rw [map_mul, hz, mul_zero])
  rw [map_mul, eval_C] at he
  mist only [hε, pos, he, hb m hm]

private theorem continue_system [NumberField F] [Finite σ] [Finite ι]
    (p : ι → MvPolynomial σ F) (r : ℝ) (hr : 0 < r) :
    ∃ ε, 0 < ε ∧ ∀ w z z', Respects F w ε z z' →
      (∀ j, w.v (z' j) ≤ 1) → (∀ i, aeval z (p i) = 0) →
      ∃ y, (∀ j, w.v (z' j - y j) < r) ∧ ∀ i, aeval y (p i) = 0 := by
  obtain ⟨δ, hδ, approx⟩ := approx_zero (algebraMap F ℂ) World.v (by
    intro x
    obtain ⟨c, hc⟩ := Slack.exists_majorant_v (le_alg F x.property)
    exact ⟨c.bound, fun w => (hc w).trans (c.le_bound w)⟩) p r hr
  let P i := (p i).map (algebraMap F ℂ)
  have mem i d : (P i).coeff d ∈ F := by
    rw [show (P i).coeff d = _ from coeff_map ..]
    exact ((p i).coeff d).property
  let coeff (a : Σ i, (P i).support) := (P a.1).coeff a.2
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v_finite (x := coeff)
    (fun a => le_alg F (mem a.1 a.2))
  obtain ⟨ε, hε, hsmall⟩ := exists_between (div_pos hδ c.bound_pos)
  refine ⟨ε, hε, fun w z z' h hz' hz => approx w z' hz' (fun i => ?_)⟩
  have ev (u : σ → ℂ) : (P i).eval u = eval₂Hom (algebraMap F ℂ) u (p i) := eval_map ..
  rw [← ev]
  refine (h.bound hε c.bound_pos (P i) (mem i) ?_ ((ev z).trans (hz i))).trans_lt
    ((lt_div_iff₀ c.bound_pos).mp hsmall)
  exact fun d hd => (hc w ⟨i, d, hd⟩).trans (c.le_bound w)

/-- Uniform transfer on the addition graph. -/
public theorem continue_graph (X : AV) [X.Standard] [NumberField F] (h : X.Defined F)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ ε, 0 < ε ∧ ∀ (w : World) [Mist.Ultra w.v] (u u' : Fin 3 → X.ι → ℂ),
      Respects F w ε (Function.uncurry u) (Function.uncurry u') →
      (∀ j, w.sup (u j) = 1) → (∀ j, w.sup (u' j) = 1) → Graph X u →
      ∃ t, (∀ j, w.sup (u' j - t j) < r) ∧ (∀ j, w.sup (t j) = 1) ∧ Graph X t := by
  obtain ⟨I, _, p, eqs⟩ := graph_equations X h
  obtain ⟨ε, hε, good⟩ := continue_system p r hr
  refine ⟨ε, hε, fun w _ u u' hrel hu hu' hg => ?_⟩
  obtain ⟨y, hy, hy'⟩ := good w _ _ hrel
    (fun j => (w.le_sup (u' j.1) j.2).trans (hu' j.1).le)
    ((eqs u (fun j => w.sup_pos.mp (by rw [hu]; exact one_pos))).mp hg)
  let t := Function.curry y
  have near j : w.sup (u' j - t j) < r := w.sup_lt hr fun i => hy (j, i)
  have unit j : w.sup (t j) = 1 := by mist only [near j, hu' j, hr']
  exact ⟨t, near, unit, (eqs t (fun j => w.sup_pos.mp (by rw [unit]; exact one_pos))).mpr hy'⟩

end SAV.Trap
