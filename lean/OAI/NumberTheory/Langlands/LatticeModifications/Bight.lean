module

public import OAI.NumberTheory.Langlands.LatticeModifications.Narrow
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# Constant-height concentration and detection

Variant of `Narrow` (including reuse of parts of its proofs).
Keep imaginary parts *fixed*, by taking very negative centers and
very far evaluation tests for the low inequality. Works also when
glow information is only available at those imaginary parts; useful
when working on a small patch in height space.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory Filter Topology Probe DG Lab

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}

private theorem ends (d : σ → ℕ) {v : σ → ℝ}
    (hv : (orthant σ).Pos v)
    {e : ℝ} (he : 0 < e) (a : σ → ℚ) :
    ∃ z, Lab.im z = v ∧ left d z (real a) < e ∧
      ∃ b, a ≤ b ∧ right d z (real b) < e := by
  obtain ⟨c, hc⟩ := exists_gt ((dim d : ℝ) / e)
  have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc
  have hs : (∑ i, (d i : ℝ) * c⁻¹) < e := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← div_eq_mul_inv, div_lt_iff₀ hc0, mul_comm]
    exact (div_lt_iff₀ he).mp hc
  let z (i : σ) : ℂ := ⟨-(a i) - c * v i, v i⟩
  choose b hb using fun i => exists_rat_gt (a i + 2 * (c * v i))
  refine ⟨z, rfl, lt_of_le_of_lt ?_ hs, b, ?_, lt_of_le_of_lt ?_ hs⟩
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (angle_far' (z := z i) (hv i) hc0 ?_) (by positivity)
    dsimp [z, real]
    exact le_of_eq (by ring)
  · intro i
    have vi := mul_pos hc0 (hv i)
    exact_mod_cast (by linarith [hb i] : (a i : ℝ) ≤ b i)
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (angle_far (z := z i) (hv i) hc0 ?_) (by positivity)
    dsimp [z, real]
    linarith [hb i]

namespace Light

variable {C : DGCat.{0}} [Stable C] {M : Metal} {j : Light C M d}
variable [PricingAPI]

set_option backward.isDefEq.lazyProjDelta false

/-- Uniform concentration position at fixed height. -/
theorem bight (j : Light C M d) (m : M.Good)
    {v : σ → ℝ} (hv : (orthant σ).Pos v) (a : σ → ℚ) {e : ℝ} (he : 0 < e) :
    ∃ z, Lab.im z = v ∧ ∀ {p r}, Glows j p z r →
      ∀ X, (∀ t, a ≤ t → M.ok ((j.eval t).obj X)) → p.Ioc (-e) e X := by
  obtain ⟨z, eq, left, b, hb, right⟩ := ends d hv he (a+1)
  refine ⟨z, eq, ?_⟩
  intro p r h X hx
  have hz : z ∈ upper := show (orthant σ).Pos (Lab.im z) from eq.symm ▸ hv
  have cost := h.shows m
  have good (w : σ → ℚ) (h : ∀ i, a i < w i) :
      ∀ᶠ x in 𝓝 w, M.price.Ge 0 ((j.eval x).obj X) ∧ M.price.Low 0 ((j.eval x).obj X) := by
    have cmp : ∀ᶠ x in 𝓝 w, ∀ i, a i ≤ x i := eventually_all.mpr
      fun i => (continuous_apply i).continuousAt.eventually (le_mem_nhds (h i))
    exact cmp.mono fun x b => M.ok_zero m (hx x b)
  have model := Probe.model d ⟨_, m.complete⟩
  constructor
  · exact cost.high_iff.mp
      (model.recover_ge (p := 0) hz _ ((good (a+1) (by intro; simp)).mono fun _ w => w.1)
        (by linarith only [left]))
  · exact cost.low_iff.mp ((M.tariff m d z).low_mono
      (model.recover_low (p := 0) hz _
        ((good b (fun i => lt_of_lt_of_le (by simp) (hb i))).mono fun _ w => w.2))
      (by linarith only [right]))

/-- A light glowing for some prices at a fixed height. -/
def Bright (j : Light C M d) : Prop :=
  ∃ v, (orthant σ).Pos v ∧ ∀ z, Lab.im z = v → ∃ p r, Glows j p z r

theorem Bright.narrow (h : Bright j) (m : M.Good)
    (a : σ → ℚ) {e : ℝ} (he : 0 < e) :
    ∃ z p r, Glows j p z r ∧
      ∀ X, (∀ t, a ≤ t → M.ok ((j.eval t).obj X)) → p.Ioc (-e) e X := by
  obtain ⟨_, hv, hg⟩ := h
  obtain ⟨z, ez, f⟩ := bight j m hv a he
  obtain ⟨_, _, g⟩ := hg _ ez
  exact ⟨_, _, _, g, f g⟩

variable [PrismLaw]

theorem Bright.detect (h : Bright j) (m : M.Good)
    {X Y : C.Obj} (x : j.Lit X) (y : j.Lit Y)
    {f g : X ⟶ Y} (eq : ∀ᶠ t in atTop, (j.eval t).map f = (j.eval t).map g) :
    f = g := by
  obtain ⟨a, ha⟩ := eventually_atTop.mp (x.and y)
  obtain ⟨_, _, _, g, t⟩ := h.narrow m a (show (0 : ℝ) < 1/2 by norm_num)
  rw [← sub_eq_zero]
  apply (g.shows m).display'.short_zero
    (t X (fun w b => (ha w b).1)).1
    (by convert (t Y (fun w b => (ha w b).2)).2 using 2; norm_num)
  rw [Functor.map_sub, sub_eq_zero]
  exact (PrismLaw.clean d m).faithful x y _ _ eq

theorem Bright.iso (h : Bright j) (m : M.Good)
    {X Y : C.Obj} (x : j.Lit X) (y : j.Lit Y)
    (f : X ⟶ Y) (u : ∀ᶠ t in atTop, IsIso ((j.eval t).map f)) :
    IsIso f := by
  obtain ⟨_, _, _, g, _⟩ := h.narrow m 0 one_pos
  have := (g.shows m).reflectsIsomorphisms
  have := (PrismLaw.clean d m).iso x y (j.h.map f) u
  exact isIso_of_reflects_iso _ j.h

end Light

theorem Lab.Stencil.im_route_eq {z w} (e : Lab.im z = Lab.im w) (s : Stencil σ ι) :
    Lab.im (s.route z) = Lab.im (s.route w) := by
  rw [Route.im_run, Route.im_run _ w, e]

theorem Light.narrow_height
    {C : DGCat.{0}} [Stable C] {M : Metal} [PricingAPI]
    (j : Light C M d) (m : M.Good)
    {L : Lab ι} {s : Stencil σ ι} (c : s.Covers L)
    {v} (hv : L.Pos v) (a : σ → ℚ) {e : ℝ} (he : 0 < e) :
    ∃ z ∈ Probe.upper, Lab.im (s.route z) = v ∧ ∀ {p r}, Glows j p z r →
      ∀ X, (∀ t, a ≤ t → M.ok ((j.eval t).obj X)) → p.Ioc (-e) e X := by
  have x : ic v ∈ L.tube := show L.Pos (Lab.im (ic v)) by simpa
  obtain ⟨w, hw, ew⟩ := c x
  obtain ⟨z, ez, g⟩ := bight j m (show (orthant σ).Pos (Lab.im w) from hw) a he
  have hz : (orthant σ).Pos (Lab.im z) := by rw [ez]; exact hw
  refine ⟨z, hz, ?_, g⟩
  rw [s.im_route_eq ez, ew, im_ic]

theorem Light.bright_of_height
    {C : DGCat.{0}} [Stable C] {M : Metal}
    {j : Light C M d} {L : Lab ι} {s : Stencil σ ι} (c : s.Covers L)
    {v} (hv : L.Pos v)
    (h : ∀ z ∈ Probe.upper, Lab.im (s.route z) = v → ∃ p r, Glows j p z r) :
    Bright j := by
  have x : ic v ∈ L.tube := show L.Pos (Lab.im (ic v)) by simpa
  obtain ⟨w, hw, ew⟩ := c x
  refine ⟨Lab.im w, hw, ?_⟩
  intro z ez
  apply h
  · change (orthant σ).Pos (Lab.im z)
    rw [ez]
    exact hw
  · rw [s.im_route_eq ez, ew, im_ic]

end OAI.NumberTheory.Langlands.LatticeModifications
