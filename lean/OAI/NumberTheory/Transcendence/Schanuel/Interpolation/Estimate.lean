module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Phases
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Barrier

/-!
# Interpolation along a horizontal disk

A simultaneous walk in the parameter disk and the space of frames bounds the matching penalty at
a point where the frame equals the identity.
-/

public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open OAI.Analysis.MatrixNorm

open Microstates CAT Matrix Metric MeasureTheory
open scoped Kronecker Matrix.Norms.Frobenius

/-- A W-submean penalty on a pair of points. -/
structure Penalty {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [WSpace X] [WSpace Y] (P : X → Y → ℝ) : Prop where
  nonneg (x y) : 0 ≤ P x y
  lip (x y x' y') : P x y ≤ P x' y' + dist x x' + dist y y'
  continuous : Continuous (Function.uncurry P)
  submean {x y f g} : OrbitDisk f x → OrbitDisk g y →
    P x y ≤ ∫ z, P (f z) (g z) ∂circleMeasure

local notation "Mat" I:max => Matrix I I ℂ
local notation "D" => closedBall (0 : ℂ) 1

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}

@[expose] def Close (H : Mat α) : Prop := ‖H - 1‖ ≤ 1/2

theorem compact_close : IsCompact {H : Mat α | Close H} := by
  simpa only [closedBall, dist_eq_norm, Close] using!
    isCompact_closedBall (1 : Mat α) (1/2)

theorem Close.one : Close (1 : Mat α) := by simp [Close]

theorem Close.inv {H : Mat α} (h : Close H) : InversePair H H⁻¹ :=
  .of_isUnit (halfUnit h)

theorem Linked.close {p : α → Fin d} {U H} (l : Linked p U H) (h : Close U) :
    Close H := l.smaller.trans h

variable [StateSpace.Facts] [Ready] [GLAction] {m : Microstates}

private theorem edge {Y : ℂ → m.Pad α} {g : ℂ → Mat α}
    {v : m.Pad α}
    (cg : ContinuousOn g D) (cy : ContinuousOn Y D)
    (matchUp : ∀ z : Circle, Y z = m.gl (g z) v) :
    ∃ s : ℝ, 0 < s ∧ ∀ z ∈ D, ∀ H, Close H → 1 - s ≤ ‖z‖ →
      ‖H - g z‖ ≤ s → dist (Y z) (m.gl H v) ≤ 1 := by
  let S := D ×ˢ {H : Mat α | Close H}
  let ok (p : ℂ × Mat α) := max (1 - ‖p.1‖) ‖p.2 - g p.1‖
  let err (p : ℂ × Mat α) := dist (Y p.1) (m.gl p.2 v)
  have k : IsCompact S := (isCompact_closedBall ..).prod compact_close
  have cok : ContinuousOn ok S :=
    (continuousOn_const.sub continuousOn_fst.norm).sup
      (continuousOn_snd.sub (cg.comp continuousOn_fst (fun _ h => h.1))).norm
  have ce : ContinuousOn err S := fun p hp =>
    ((cy.comp continuousOn_fst (fun _ h => h.1)) p hp).dist
      (m.tendsto_gl (Close.inv hp.2) (continuousOn_snd p hp) tendsto_const_nhds)
  have pos (p) (hp : p ∈ S) : 0 < max (ok p) (1 - err p) := by
    rcases lt_or_ge 0 (ok p) with h | h
    · exact lt_max_of_lt_left h
    obtain ⟨he,hg⟩ := max_le_iff.mp h
    have h1 : ‖p.1‖ = 1 := le_antisymm (by simpa using hp.1) (by linarith)
    have hy : Y p.1 = m.gl (g p.1) v := matchUp ⟨_,mem_sphere_zero_iff_norm.mpr h1⟩
    unfold err
    rw [hy, sub_eq_zero.mp (norm_le_zero_iff.mp hg), dist_self]
    exact lt_max_of_lt_right (by norm_num)
  obtain ⟨s,hs,h⟩ := k.exists_forall_le'
    (cok.sup (continuousOn_const.sub ce)) pos
  refine ⟨s/2,half_pos hs, fun z hz H hH a b => ?_⟩
  have lt : ok (z,H) < s :=
    lt_of_le_of_lt (max_le (by linarith) b) (half_lt_self hs)
  have he := (le_max_iff.mp (h (z,H) ⟨hz,hH⟩)).resolve_left lt.not_ge
  change s ≤ 1 - dist (Y z) (m.gl H v) at he
  linarith

omit [StateSpace.Facts] [Ready] [GLAction] in
open scoped Matrix.Norms.Operator in
theorem Route.continuousOn {p : α → Fin d} {ε g} (hg : Route p ε g) : ContinuousOn g D :=
  hg.horiz.hol.continuousOn

/-- Quantitative interpolation test.
`B`: marker radius of the orbit of v.
`ρ`: penalty error on linked frames.
`η`: string interpolation error.
All at native pad scale. -/
theorem fare (p : α → Fin d) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {m : Microstates} {x : m.Pad (Fin d)} {v : m.Pad α}
        {P : m.Pad (α × Fin d) → m.Pad α → ℝ}
        {ε η ρ B : ℝ} {g : ℂ → Mat α} {Y : ℂ → m.Pad α},
      Maxwell x →
      (reel m d).Almost x (4*√ε) η →
      Penalty P →
      (∀ H, Close H → dist (m.gl H v) v ≤ B) →
      (∀ U H, Close U → Linked p U H →
        P (m.gl U (m.tensorRows (fun _ => x))) (m.gl H v) ≤ ρ) →
      Route p ε g →
      WHolo Y D →
      (∀ z : Circle, Y z = m.gl (g z) v) →
      ∀ z ∈ D, g z = 1 →
        P (m.tensorRows (fun _ => x)) (Y z) ≤
          ρ + (6 * √(Fintype.card α)) * η + 1 + K * (ε * B) := by
  obtain ⟨K,hK,h⟩ := barrier p
  refine ⟨2*K, by positivity, ?_⟩
  intro m x v P ε η ρ B g Y hx almost hP marker link route hol rim z hz one
  obtain ⟨s,hs,bdry⟩ := edge route.continuousOn hol.continuousOn rim
  obtain ⟨N,δ,_,budget,run⟩ := h route hs
  have he := route.pos
  have hB := dist_nonneg.trans (marker _ Close.one)
  have near (n : ℕ) (hn : n ≤ N) :
      dist (parallel α x δ n) (m.tensorRows (fun _ => x)) ≤
        √(Fintype.card α) * (3*η) := by
    apply parallel_near almost (by positivity)
    rw [mul_pow, Real.sq_sqrt he.le]
    exact le_trans (by gcongr : _ ≤ (N:ℝ) * δ^2) (by linarith)
  let e (n : ℕ) (z : ℂ) (U : Mat (α × Fin d)) :=
    P (m.gl U (parallel α x δ n)) (Y z)
  have crude (n : ℕ) (hn : n ≤ N) {z U H} (safe : Safe p z U H) :
      e n z U ≤ ρ + √(Fintype.card α) * (3*η) + dist (Y z) (m.gl H v) := by
    refine (hP.lip _ _ _ _).trans
      (add_le_add (add_le_add (link U H safe.half safe.link) ?_) le_rfl)
    rw [m.dist_gl (Close.inv safe.half)]
    exact near n hn
  have toll : Toll p g s (2*B) (ρ + √(Fintype.card α) * (3*η) + 1) N δ e := by
    constructor
    · intro n z U H hn safe
      have yz : dist (Y z) v ≤ B := by
        apply (hol.psh_dist (.const v _)).le_const_closedBall one_pos _ z safe.param
        intro z hz
        exact (congrArg (dist · v) (rim ⟨z,hz⟩)).le.trans
          (marker _ ((route.near _ (sphere_subset_closedBall hz)).trans route.lim))
      refine (crude n hn safe).trans ?_
      linarith only [yz, marker H (safe.link.close safe.half),
        dist_triangle (Y z) v (m.gl H v), dist_comm v (m.gl H v)]
    · intro n z U H hn safe h1 h2
      exact (crude n hn safe).trans
        (add_le_add le_rfl (bdry _ safe.param _ (safe.link.close safe.half) h1 h2))
    · intro z U H safe q map S phase n
      have iu := Close.inv safe.half
      have Xstep := (parallel_step hx phase δ n).map (m.wMap_gl iu)
      simp only [← m.gl_mul iu (.of_isUnit (Matrix.isUnit_exp _))] at Xstep
      have Ystep := OrbitDisk.affine hol map
      exact ⟨loop_integrable
          (hP.continuous.comp (Xstep.continuous.prodMk Ystep.continuous)),
        hP.submean Xstep Ystep⟩
  have fin := run (by positivity) toll z hz one
  unfold e at fin
  rw [m.gl_one] at fin
  refine (hP.lip _ _ (parallel α x δ N) (Y z)).trans ?_
  rw [dist_self, dist_comm]
  linarith only [fin, near N le_rfl]

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
