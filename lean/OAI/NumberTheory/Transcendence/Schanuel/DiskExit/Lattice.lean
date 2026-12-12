module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Approximation
public import OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
import OAI.Analysis.Harmonic.Poisson

/-!
# Exit disks for elliptic lattices

A finite collection of disks shares a continuous bound on the error at
the boundary. Interpolation gives a continuous loop from the chosen
lattice points and a fallback value.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskExit

open EllipticTwist CAT Metric Real MeasureTheory Filter
open scoped UpperHalfPlane Topology unitInterval

def Elliptic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : ℍ, 1/2 ≤ τ.im → ∀ r : ℝ, 0 < r →
    Disks (lat τ) r (C * τ.im * (τ.im + |log r|))

theorem approx : Approx := by
  intro h ch ε he
  obtain ⟨f, hf, he⟩ := poisson.exists_analytic zero_lt_one ch he
  exact ⟨f, hf, fun z hz => ⟨(he z hz).1.le, (he z hz).2.le⟩⟩

theorem Elliptic.of_estimates : Potential → Elliptic := by
  rintro ⟨C, hC, h⟩
  refine ⟨(4/π)*(C+1), by positivity, ?_⟩
  intro τ hτ r hr
  have hi := τ.im_pos
  obtain ⟨f, hf, he⟩ := h τ hτ
  refine (approx.disks hr hi (by positivity) hf fun w hw => he w r hr hw).mono ?_
  calc
    _ ≤ _ * _ * ((C+1) * (τ.im + |log r|)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [abs_nonneg (log r)]
    _ = _ := by ring

theorem lat_sep {τ : ℍ} (hτ : 1/2 ≤ τ.im) {m n : IntRow} (hne : m ≠ n) :
    1/2 ≤ dist (lat τ m) (lat τ n) := by
  simpa only [sub_eq_add_neg, lat_add, lat_neg, dist_eq_norm]
    using norm_lat hτ (sub_ne_zero.mpr hne)

/-- Finite simultaneous family of exit disks. -/
structure SimultaneousExit (X : Type*) (τ : ℍ) (r : ℝ) (x : X → ℂ) (B ε : ℝ) where
  d : ℂ → X → ℂ
  hol (i : X) : AnalyticOnNhd ℂ (fun z => d z i) (closedBall 0 1)
  zero : d 0 = x
  lower (z : ℂ) (hz : z ∈ closedBall 0 1) (i : X) (m : IntRow) :
    min r (dist (x i) (lat τ m)) ≤ dist (d z i) (lat τ m)
  moment (i : X) : ∫ z : Circle, ‖d z i - x i‖ ^ 2 ∂circleMeasure ≤ B
  q : Circle → ℝ
  nonneg (z : Circle) : 0 ≤ q z
  continuous_q : Continuous q
  small : ∫ z, q z ∂circleMeasure ≤ ε
  n : Circle → X → IntRow
  near (z : Circle) : q z < 1 → ∀ i, dist (d z i) (lat τ (n z i)) < 2 * r
  stable (z : Circle) : q z < 1 → ∀ᶠ w in 𝓝 z, n w = n z

variable {X : Type*} {τ : ℍ} {r : ℝ} {x : X → ℂ} {B ε : ℝ}

private theorem contB {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Continuous (fun z : Circle => f z) :=
  h.continuousOn.comp_continuous continuous_subtype_val
    fun z => sphere_subset_closedBall z.property

theorem Disks.cast [Finite X] (h : Disks (lat τ) r B)
    (hτ : 1/2 ≤ τ.im) (hr : 0 < r) (hr' : r ≤ 1/8) (x : X → ℂ) (he : 0 < ε) :
    Nonempty (SimultaneousExit X τ r x B ε) := by
  classical
  let := Fintype.ofFinite X
  let δ := ε / (Fintype.card X + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  choose f hol zero lower moment small using fun i => h (x i) _ hδ
  simp only [avg_eq_integral_one] at moment small
  let g (i : X) (z : Circle) := charge (lat τ) r (f i z)
  let q (z : Circle) := ∑ i, g i z
  have gp i z : 0 ≤ g i z := charge_nonneg ..
  have gc i : Continuous (g i) := (continuous_charge ..).comp (contB (hol i))
  have qc : Continuous q := continuous_finsetSum _ fun _ _ => gc _
  have pick (z : Circle) (i : X) :
      ∃ m, q z < 1 → dist (f i z) (lat τ m) < 2 * r := by
    by_cases hz : q z < 1
    · have : g i z ≤ q z :=
        Finset.single_le_sum (f := fun j => g j z) (fun j _ => gp j z)
          (Finset.mem_univ _)
      obtain ⟨m, hm⟩ := charge_lt hr (this.trans_lt hz)
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose n hn using pick
  refine ⟨⟨fun z i => f i z, hol, funext zero, fun z hz i => lower i z hz, moment,
    q, (fun z => Finset.sum_nonneg fun i _ => gp i z), qc, ?_, n,
    fun z hz i => hn z i hz, ?_⟩⟩
  · unfold q
    rw [integral_finsetSum _ fun i _ => loop_integrable (gc i)]
    calc
      _ ≤ ∑ _i : X, δ := Finset.sum_le_sum fun i _ => (small i).le
      _ ≤ ε := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [δ]
        rw [← mul_div_assoc]
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  · intro z hz
    have : ∀ᶠ w : Circle in 𝓝 z, ∀ i, dist (f i w) (lat τ (n z i)) < 2 * r :=
      eventually_all.mpr fun i =>
        ((contB (hol i)).dist continuous_const).continuousAt.eventually
          (gt_mem_nhds (hn z i hz))
    filter_upwards [this, qc.continuousAt.eventually (gt_mem_nhds hz)] with w h hq
    funext i
    by_contra ne
    have := (lat_sep hτ ne).trans (dist_triangle _ (f i w) _)
    rw [dist_comm _ (f i w)] at this
    linarith [hn w i hq, h i]

namespace SimultaneousExit

variable (P : SimultaneousExit X τ r x B ε)

theorem continuous_d (i : X) : Continuous (fun z : Circle => P.d z i) :=
  contB (P.hol i)

/-- Blend from successful knot state to fallback as failure charge rises. -/
def t (z : Circle) : I := Set.projIcc 0 1 zero_le_one (4 * P.q z - 1)

theorem continuous_t : Continuous P.t :=
  continuous_projIcc.comp ((continuous_const.mul P.continuous_q).sub continuous_const)

theorem t_zero (z : Circle) (h : P.q z ≤ 1/4) : P.t z = 0 :=
  Set.projIcc_of_le_left _ (by linarith)

theorem t_one (z : Circle) (h : 1/2 ≤ P.q z) : P.t z = 1 :=
  Set.projIcc_of_right_le _ (by linarith)

variable {Y Z : Type*} [MetricSpace Y] [Space Y] [MetricSpace Z] [Space Z]

/-- Continuous loop of knot states, with fallback, blended by a chord. -/
def loop (hit : (X → IntRow) → Y) (miss : Y) : C(Circle, Y) where
  toFun z := chord (hit (P.n z)) miss (P.t z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : P.q z < 1
    · have c : Continuous (fun w => chord (hit (P.n z)) miss (P.t w)) :=
        continuous_chord continuous_const continuous_const P.continuous_t
      apply c.continuousAt.congr
      filter_upwards [P.stable z hz] with w hw
      rw [hw]
    · apply (continuousAt_const (y := miss)).congr
      filter_upwards [P.continuous_q.continuousAt.eventually
        (lt_mem_nhds (show 1/2 < P.q z by linarith))] with w hw
      rw [P.t_one w hw.le, chord_one]

variable {hit : (X → IntRow) → Y} {miss : Y} {z : Circle}

theorem loop_apply :
    P.loop hit miss z = chord (hit (P.n z)) miss (P.t z) := rfl

theorem of_loop₂ {hit' : (X → IntRow) → Z} {miss' : Z} {R : Y → Z → Prop}
    (hc : ∀ {a b : Y} {c d : Z}, R a c → R b d → ∀ u : I,
      R (chord a b u) (chord c d u))
    (hh : P.q z < 1 → R (hit (P.n z)) (hit' (P.n z)))
    (hm : 1/4 < P.q z → R miss miss') :
    R (P.loop hit miss z) (P.loop hit' miss' z) := by
  rw [loop_apply, loop_apply]
  rcases le_or_gt (P.q z) (1/4) with h | h
  · rw [P.t_zero z h, chord_zero, chord_zero]
    exact hh (by linarith)
  by_cases h' : P.q z < 1
  · exact hc (hh h') (hm h) _
  rw [P.t_one z (by linarith), chord_one, chord_one]
  exact hm h

theorem of_loop {R : Y → Prop} (hc : Geoconvex {y | R y})
    (hh : P.q z < 1 → R (hit (P.n z))) (hm : 1/4 < P.q z → R miss) :
    R (P.loop hit miss z) :=
  P.of_loop₂ (hit' := hit) (miss' := miss) (R := fun y _ => R y)
    (fun ha hb => hc ha hb) hh hm

theorem loop_mem {s : Set Y} (hc : Geoconvex s)
    (hh : P.q z < 1 → hit (P.n z) ∈ s) (hm : 1/4 < P.q z → miss ∈ s) :
    P.loop hit miss z ∈ s :=
  P.of_loop (R := fun y => y ∈ s) hc hh hm

end SimultaneousExit

end OAI.NumberTheory.Transcendence.Schanuel.DiskExit
