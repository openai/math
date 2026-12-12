module
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.SecondMoment

/-!
# Iterated averages of an isometric orbit

Suppose an interpolated disk approximates the orbit up to radius r. If nδ² ≤ r²/16, the
displacement after n updates at radius δ is at most three times the approximation error.
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Metric MeasureTheory CAT

local notation "D" => closedBall (0 : ℂ) 1

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]

/-- Unbundled interpolation predicate for a loop and its center. -/
structure OrbitDisk (f : Circle → X) (x : X) : Prop where
  continuous : Continuous f
  eqn : wCenter (⟨f,continuous⟩ : C(Circle, X)) = x

namespace OrbitDisk

variable {x y : X} {f g : Circle → X}

theorem congr (h : OrbitDisk f x) (he : ∀ z, f z = g z) : OrbitDisk g x :=
  funext he ▸ h

theorem unique (h : OrbitDisk f x) (h' : OrbitDisk f y) : x = y :=
  h.eqn.symm.trans h'.eqn

theorem map (h : OrbitDisk f x) {φ : X → Y} (hm : WMap φ) :
    OrbitDisk (fun z => φ (f z)) (φ x) :=
  ⟨hm.continuous.comp h.continuous, (hm.map _ _ (fun _ => rfl)).symm.trans (congrArg _ h.eqn)⟩

theorem dist_le (h : OrbitDisk f x) (h' : OrbitDisk g y) :
    dist x y ≤ ∫ z, dist (f z) (g z) ∂circleMeasure := by
  rw [← h.eqn, ← h'.eqn]
  exact dist_wCenter_le _ _

theorem affine {G : ℂ → X} (h : WHolo G D) {z t : ℂ}
    (hm : Set.MapsTo (fun w => z + t*w) D D) :
    OrbitDisk (fun v => G (z + t*v)) (G z) := by
  refine ⟨h.continuousOn.comp_continuous (by fun_prop) (fun v => hm (by simp)), ?_⟩
  exact (h.center _ ⟨by fun_prop, by fun_prop⟩ hm _ (fun _ => rfl)).trans (by simp)

theorem rotate [DiskSpace X] (h : OrbitDisk f x) (u : Circle) :
    OrbitDisk (fun v => f (v*u)) x := by
  obtain ⟨G,hG,bd⟩ := DiskSpace.extend (⟨f,h.continuous⟩ : C(Circle,X))
  have root := hG.center id ⟨continuousOn_id, differentiableOn_id⟩ (fun _ h => h)
    ⟨f,h.continuous⟩ (fun z => (bd z).symm)
  rw [h.eqn] at root
  rw [root]
  have map : Set.MapsTo (fun w => 0 + (u : ℂ)*w) D D := fun w hw => by simpa using hw
  apply (affine hG map).congr
  intro z
  simp only [zero_add]
  rw [mul_comm]
  exact bd (z*u)

end OrbitDisk

/-- A one-parameter group compatible with W and distance. -/
structure IsometricOrbit (X : Type*) [MetricSpace X] [WSpace X] where
  act : ℂ → X → X
  cont (x : X) : Continuous (fun z => act z x)
  iso (z : ℂ) : Isometry (act z)
  walk (z : ℂ) : WMap (act z)
  rule (z w : ℂ) (x : X) : act z (act w x) = act (z+w) x
  base (x : X) : act 0 x = x

namespace IsometricOrbit

variable (R : IsometricOrbit X)

def loop (δ : ℝ) (x : X) : C(Circle, X) :=
  ⟨fun v => R.act ((δ : ℂ) * v) x, (R.cont x).comp (by fun_prop)⟩

def frame (x : X) (δ : ℝ) : ℕ → X
  | 0 => x
  | n+1 => wCenter (R.loop δ (frame x δ n))

theorem update (x : X) (δ : ℝ) (n : ℕ) :
    OrbitDisk (fun v => R.act ((δ : ℂ)*v) (R.frame x δ n)) (R.frame x δ (n+1)) :=
  ⟨(R.loop δ (R.frame x δ n)).continuous, by rw [frame]; rfl⟩

def Almost (x : X) (r η : ℝ) : Prop :=
  ∃ G : ℂ → X, WHolo G D ∧ ∀ z ∈ D, dist (R.act (r*z) x) (G z) ≤ η

variable {R} {x : X} {r η δ : ℝ}

theorem Almost.slow (h : R.Almost x r η) (hr : 0 < r) {n : ℕ}
    (hn : n * δ^2 ≤ r^2 / 16) :
    dist (R.frame x δ n) x ≤ 3*η := by
  obtain ⟨G,hG,near⟩ := h
  have near0 : dist x (G 0) ≤ η := by simpa [R.base] using near 0 (by simp)
  have he : 0 ≤ η := dist_nonneg.trans near0
  let t : ℂ := δ / (r : ℂ)
  have time : n * ‖t‖^2 ≤ 1/16 := by
    rw [show ‖t‖^2 = δ^2 / r^2 by simp [t,div_pow], ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith
  let move (m : ℕ) (z : ℂ) := R.act (r*z) (R.frame x δ m)
  let score (m : ℕ) (z : ℂ) := η + 12*η * (‖z‖^2 + m * ‖t‖^2)
  suffices ind : ∀ m : ℕ, m * ‖t‖^2 ≤ 1/16 →
      dist (R.frame x δ m) x ≤ 3*η ∧ ∀ z ∈ D, dist (move m z) (G z) ≤ score m z
      from (ind n time).1
  intro m hm
  induction m with
  | zero =>
    refine ⟨by simpa [frame] using (by positivity : 0 ≤ 3*η),
      fun z hz => ?_⟩
    unfold move score
    rw [frame]
    exact (near z hz).trans (le_add_of_nonneg_right (by positivity))
  | succ m ih =>
    have sm : m * ‖t‖^2 ≤ 1/16 := le_trans (by gcongr; omega) hm
    have st : ‖t‖ ≤ 1/2 := by
      push_cast at hm
      exact le_of_sq_le_sq (by linarith [show 0 ≤ m*‖t‖^2 by positivity]) (by norm_num)
    have inner (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
        dist (move (m+1) z) (G z) ≤ score (m+1) z := by
      have map : Set.MapsTo (fun w => z + t*w) D D := by
        intro w hw
        have : ‖t*w‖ ≤ ‖t‖ := by
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using hw)
        exact mem_closedBall_zero_iff.mpr (by linarith [norm_add_le z (t*w)])
      have h₁ := OrbitDisk.affine hG map
      have h₂ : OrbitDisk (fun v => move m (z + t*v)) (move (m+1) z) := by
        apply ((R.update x δ m).map (R.walk _)).congr
        intro v
        unfold move
        rw [R.rule, mul_add, ← mul_assoc, show (r : ℂ) * t = δ by
          exact mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
      refine (h₂.dist_le h₁).trans ?_
      calc
        _ ≤ ∫ v : Circle, score m (z + t*v) ∂circleMeasure :=
          integral_mono (loop_integrable (h₂.continuous.dist h₁.continuous))
            (loop_integrable (by unfold score; fun_prop))
            (fun _ => (ih sm).2 _ (map (by simp)))
        _ = score (m+1) z := by
          unfold score
          rw [integral_add, integral_const_mul, integral_add, orbit_second]
          · simp only [integral_const, probReal_univ, one_smul, Nat.cast_add, Nat.cast_one]
            ring
          all_goals exact loop_integrable (by fun_prop)
    have base : dist (R.frame x δ (m+1)) x ≤ 3*η := by
      refine (dist_triangle _ (G 0) _).trans ?_
      rw [dist_comm _ x]
      have at0 := inner 0 (by norm_num)
      simp only [score, move, mul_zero, R.base, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add] at at0
      linarith [mul_le_mul_of_nonneg_left hm he]
    refine ⟨base, fun z hz => ?_⟩
    rcases le_total ‖z‖ (1/2) with hz'|hz'
    · exact inner z hz'
    refine (dist_triangle _ (R.act (r*z) x) _).trans ?_
    unfold move score
    rw [(R.iso _).dist_eq]
    refine (add_le_add base (near z hz)).trans ?_
    have sq : (1/2)^2 ≤ ‖z‖^2 + ((m+1 : ℕ) : ℝ) * ‖t‖^2 :=
      le_add_of_le_of_nonneg (by gcongr) (by positivity)
    linarith [mul_le_mul_of_nonneg_left sq he]

end IsometricOrbit

end OAI.NumberTheory.Transcendence.Schanuel.Interpolation
