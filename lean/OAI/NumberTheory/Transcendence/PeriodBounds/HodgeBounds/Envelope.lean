module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RankExhaustion
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.StepComparison

/-!
# Distance profiles after recentering

Application of Current (*Arithmetic estimates* §H2), at a single scale.

* `debut`: recenter from a cap interval to a new floor J.
* `debut_dist`: isometry on capped states.
* `Payout.debut_zero`: quantitative K3-profile formula
  for the recentered state itself.

And explicit formulas for two-level comparisons in D and recentered
spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Digit] {A : Arena}
variable {X Y L H : Type} [Alphabet X] [Alphabet Y] [Alphabet L] [Alphabet H]
variable (G : Glow A)

lemma podium_score (e : X ≃ L × H) (t : Therm) (r : ℝ) :
    dist (run e.symm (A.anchor L t.l ⊠ A.anchor H t.u)) (A.anchor X r) ^ 2 =
      (t.l-r)^2 * width L + (t.u-r)^2 * width H := by
  rw [← A.run_anchor e.symm, dist_run, A.anchor_prod, sq_pack, dist_anchor_sq, dist_anchor_sq]

lemma bilevel_score [Facts] (e : X ≃ L × H) {l h r : ℝ}
    (hl : 0 ≤ l) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    dist (G.bilevel e l h) (G.tile X r) ^ 2 =
      (l-r)^2 * width L + (h-r)^2 * width H := by
  rw [Glow.bilevel, ← G.run_tile e.symm hr, dist_run, G.tile_prod _ _ hr,
    sq_pack, G.dist_tile _ hl hr, G.dist_tile _ hh hr]
  simp [mul_pow, Real.dist_eq, Real.sq_sqrt (width_nonneg _)]

variable [AddCommGroup X] [AddCommGroup Y]

def debut (t : Therm) (J : ℝ) (x : A X) : G X :=
  G.record (A.shift x (J - t.l))

variable {t : Therm} {J : ℝ}

theorem debut_lower (hJ : 0 ≤ J) :
    debut G t J (A.anchor X t.l) = G.tile X J := by
  rw [debut, shift_anchor, add_sub_cancel, G.record_anchor _ hJ]

theorem debut_upper (hJ : 0 ≤ J) :
    debut G t J (A.anchor X t.u) = G.tile X (J + t.width) := by
  rw [debut, shift_anchor, show t.u + (J-t.l) = J + t.width by unfold Therm.width; ring,
    G.record_anchor _ (add_nonneg hJ t.width_nonneg)]

variable [Facts]

omit [Alphabet X] in
theorem debut_caps {x : A X} (hJ : 0 ≤ J) (hx : Caps t.l t.u x) :
    Caps 0 (J + t.width) (A.shift x (J - t.l)) := by
  apply (hx.shift (J - t.l)).mono
  · rwa [add_sub_cancel]
  · exact le_of_eq (by unfold Therm.width; ring)

theorem debut_dist {x y : A X} (hJ : 0 ≤ J) (hx : Caps t.l t.u x) (hy : Caps t.l t.u y) :
    dist (debut G t J x) (debut G t J y) = dist x y :=
  (G.dist_record (debut_caps hJ hx) (debut_caps hJ hy)).trans (A.dist_shift_shift ..)

theorem debut_pack {x : A X} {y : A Y} (hJ : 0 ≤ J) (hx : Caps t.l t.u x) (hy : Caps t.l t.u y) :
    debut G t J (x ⊠ y) = debut G t J x ⊠ debut G t J y := by
  rw [debut, shift_pack]
  exact G.record_pack (debut_caps hJ hx) (debut_caps hJ hy)

theorem debut_run {x : A X} (hJ : 0 ≤ J) (hx : Caps t.l t.u x) (e : X ≃+ Y) :
    debut G t J (run e.toEquiv x) = run e.toEquiv (debut G t J x) := by
  rw [debut, ← A.run_shift]
  exact G.record_run (debut_caps hJ hx) e

theorem debut_dist_zero {x : A X} (hJ : 0 ≤ J) (hx : Caps t.l t.u x) :
    dist (debut G t J x) (G.tile X 0) = dist (A.shift x (J - t.l)) (A.anchor X 0) := by
  rw [debut, ← G.record_anchor _ le_rfl]
  exact G.dist_record (debut_caps hJ hx) (caps_anchor A le_rfl (add_nonneg hJ t.width_nonneg))

theorem Payout.debut_zero {x : A X} {v ε : ℝ} (h : Payout t x v ε) (hJ : 0 ≤ J) :
    |dist (debut G t J x) (G.tile X 0) ^ 2 -
      (J ^ 2 * (width X - v) + (J + t.width) ^ 2 * v)| ≤
      t.width * (2 * J + t.width) * ε := by
  rw [debut_dist_zero G hJ h.caps]
  simpa only [abs_of_nonneg hJ] using h.shift_zero J

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
