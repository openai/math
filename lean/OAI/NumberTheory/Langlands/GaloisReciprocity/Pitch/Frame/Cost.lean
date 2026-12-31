module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project

/-!
# Inequalities and proximity modulo negligible errors
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame

open Analysis.Langlands

open Filter

variable {I : Type} {U : UFrame I} {s : Frame U}

namespace CostLE

variable {x y z u v : U.H ℝ}

lemma of_le (h : x ≤ y) : s.CostLE x y := by
  simp [CostLE, max_eq_right (sub_nonpos.mpr h)]

@[simp, refl] lemma refl (x : U.H ℝ) : s.CostLE x x := of_le le_rfl

lemma rfl : s.CostLE x x := refl x

lemma of_bound (hz : Negligible s.M z) (h : x ≤ y + z) : s.CostLE x y :=
  hz.abs.mono (leO_of_le (le_max_right _ _)
    (max_le ((sub_le_iff_le_add'.mpr h).trans (le_abs_self _)) (abs_nonneg _)))

lemma bound (h : s.CostLE x y) : ∃ z, Negligible s.M z ∧ x ≤ y + z :=
  ⟨_, h, sub_le_iff_le_add'.mp (le_max_left _ _)⟩

lemma trans (h : s.CostLE x y) (g : s.CostLE y z) : s.CostLE x z := by
  obtain ⟨_, ha, ha'⟩ := h.bound
  obtain ⟨_, hb, hb'⟩ := g.bound
  exact of_bound (ha.add hb) (by linarith)

lemma trans_le (h : s.CostLE x y) (g : y ≤ z) : s.CostLE x z := h.trans (of_le g)

instance : Trans s.CostLE s.CostLE s.CostLE := ⟨trans⟩

instance : Trans s.CostLE (· ≤ ·) s.CostLE := ⟨trans_le⟩

instance : Trans (· ≤ ·) s.CostLE s.CostLE := ⟨fun h => trans (of_le h)⟩

lemma add (h : s.CostLE x y) (g : s.CostLE u v) : s.CostLE (x + u) (y + v) := by
  obtain ⟨_, ha, ha'⟩ := h.bound
  obtain ⟨_, hb, hb'⟩ := g.bound
  exact of_bound (ha.add hb) (by linarith)

lemma neg (h : s.CostLE x y) : s.CostLE (-y) (-x) := by
  simpa [CostLE, sub_eq_add_neg, add_comm] using h

lemma sub (h : s.CostLE x y) (g : s.CostLE u v) : s.CostLE (x - v) (y - u) :=
  sub_eq_add_neg x v ▸ sub_eq_add_neg y u ▸ h.add g.neg

lemma mul_left (h : s.CostLE x y) (hu : 0 ≤ u) (hu' : Moderate s.M u) :
    s.CostLE (u * x) (u * y) := by
  obtain ⟨_, ha, ha'⟩ := h.bound
  apply of_bound (hu'.mul_negligible ha)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ha' hu

lemma mul_right (h : s.CostLE x y) (hu : 0 ≤ u) (hu' : Moderate s.M u) :
    s.CostLE (x * u) (y * u) := by rw [mul_comm x, mul_comm y]; exact h.mul_left hu hu'

lemma of_sq (h : s.CostLE (x^2) (y^2)) (hy : 0 ≤ y) : s.CostLE x y := by
  rcases le_or_gt x y with hxy|hxy
  · exact of_le hxy
  rw [CostLE, max_eq_left (sub_nonneg.mpr hxy.le)]
  have hsq : Negligible s.M ((x - y)^2) :=
    Negligible.mono h (leO_of_le (sq_nonneg _) (le_max_of_le_left (by nlinarith)))
  by_contra hn
  apply hn
  have hne := sub_ne_zero.mpr hxy.ne'
  simpa [pow_two, hne] using hsq.div hn

lemma moderate (h : s.CostLE x y) (hx : 0 ≤ x) (hy : Moderate s.M y) : Moderate s.M x := by
  obtain ⟨_, ha, ha'⟩ := h.bound
  exact (hy.add ha.moderate).of_le hx ha'

lemma negligible (h : s.CostLE x 0) (hx : 0 ≤ x) : Negligible s.M x := by
  simpa [CostLE, max_eq_left hx] using h

lemma zero (h : Negligible s.M x) : s.CostLE x 0 :=
  of_bound h (by simp)

lemma antisymm (h : s.CostLE x y) (g : s.CostLE y x) : Negligible s.M (x - y) := by
  rcases le_total y x with hy|hx
  · rwa [CostLE, max_eq_left (sub_nonneg.mpr hy)] at h
  · rw [CostLE, max_eq_left (sub_nonneg.mpr hx)] at g
    simpa using g.neg

end CostLE

variable {X Y : I → Type} [∀ i, PseudoMetricSpace (X i)] [∀ i, PseudoMetricSpace (Y i)]

noncomputable section

/-- Germ distance. -/
def hd (_s : Frame U) (x y : ∀ i, X i) : U.H ℝ := U.cls fun i => dist (x i) (y i)

@[ultra_rule]
lemma hd_def (s : Frame U) (x y : ∀ i, X i) :
    s.hd x y = U.cls fun i => dist (x i) (y i) := rfl

@[simp] lemma hd_self (x : ∀ i, X i) : s.hd x x = 0 := by ultra with i; simp

lemma hd_nonneg {x y : ∀ i, X i} : 0 ≤ s.hd x y := by ultra with i; exact dist_nonneg

lemma hd_comm (x y : ∀ i, X i) : s.hd x y = s.hd y x := by ultra with i; rw [dist_comm]

lemma hd_triangle (x y z : ∀ i, X i) : s.hd x z ≤ s.hd x y + s.hd y z := by
  ultra with i
  exact dist_triangle ..

/-- Negligibly close. -/
def Close (s : Frame U) (x y : ∀ i, X i) := Negligible s.M (s.hd x y)

/-- Moderate size. -/
def Sized [∀ i, Zero (X i)] (s : Frame U) (x : ∀ i, X i) := Moderate s.M (s.hd x 0)

variable {x y z : ∀ i, X i} {u v : ∀ i, Y i}

namespace Close

lemma negligible (h : s.Close x y) : Negligible s.M (s.hd x y) := h

@[simp, refl] lemma refl (x : ∀ i, X i) : s.Close x x := by simp [Close]

lemma rfl : s.Close x x := refl _

@[symm] lemma symm (h : s.Close x y) : s.Close y x := by rwa [Close, hd_comm]

lemma of_le {d} (h : Negligible s.M d) (le : s.hd x y ≤ d) : s.Close x y :=
  h.mono (leO_of_le hd_nonneg le)

lemma trans (h : s.Close x y) (g : s.Close y z) : s.Close x z :=
  of_le (h.negligible.add g.negligible) (hd_triangle ..)

instance : Trans (s.Close (X := X)) s.Close s.Close := ⟨trans⟩

lemma of_eventually (h : ∀ᶠ i in U.f, x i = y i) : s.Close x y := by
  apply of_le negligible_zero
  ultra [h] with i hi
  simp [hi]

lemma of_dist_le (h : s.Close x y) (le : ∀ᶠ i in U.f, dist (u i) (v i) ≤ dist (x i) (y i)) :
    s.Close u v := by
  apply of_le h.negligible
  ultra; exact le

lemma hd {w : ∀ i, X i} (h : s.Close x z) (g : s.Close y w) :
    s.CostLE (s.hd x y) (s.hd z w) :=
  CostLE.of_bound (h.negligible.add g.symm.negligible) (by
    linarith only [hd_triangle (s := s) x z y, hd_triangle (s := s) z w y])

end Close

namespace Sized

variable [∀ i, Zero (X i)]

lemma moderate (h : s.Sized x) : Moderate s.M (s.hd x 0) := h

@[simp] lemma zero : s.Sized (0 : ∀ i, X i) := by simp [Sized]

lemma of_le {d} (h : Moderate s.M d) (le : s.hd x 0 ≤ d) : s.Sized x :=
  h.of_le hd_nonneg le

lemma hd (h : s.Sized x) (g : s.Sized y) : Moderate s.M (s.hd x y) :=
  (h.moderate.add g.moderate).of_le hd_nonneg (by rw [hd_comm y]; exact hd_triangle ..)

lemma close (h : s.Sized x) (g : s.Close x y) : s.Sized y :=
  (g.symm.hd .rfl).moderate hd_nonneg h

end Sized
end

/-- Uniform negligible slack from pointwise inequalities on all germs.
Useful also for internal iterations (let the compared spaces vary freely).
No prior upper bound needed. -/
lemma uniform_cost {ι : I → Type*} [∀ i, Nonempty (ι i)]
    (f g : ∀ i, ι i → ℝ) {P : ∀ i, ι i → Prop}
    (h : ∀ a : (∀ i, ι i), (∀ᶠ i in U.f, P i (a i)) →
      s.CostLE (U.cls fun i => f i (a i)) (U.cls fun i => g i (a i))) :
    ∃ r : I → ℝ, Negligible s.M (U.cls r) ∧ (∀ i, 0 ≤ r i) ∧
      ∀ᶠ i in U.f, ∀ a, P i a → f i a ≤ g i a + r i := by
  classical
  let err (i) (a) := if P i a then min 1 (f i a - g i a) else 0
  have aux (i) : ∃ a, ∀ b, err i b ≤ max (err i a) 0 + max (err i a) 0 := by
    let z := ⨆ a, err i a
    have le a : err i a ≤ z := by
      apply le_ciSup _ a
      refine ⟨1, ?_⟩
      rintro _ ⟨b, rfl⟩
      unfold err
      split
      · exact min_le_left ..
      · exact zero_le_one
    rcases le_or_gt z 0 with hz|hz
    · exact ⟨Classical.ofNonempty, fun b =>
        (le b).trans (hz.trans (add_nonneg (le_max_right ..) (le_max_right ..)))⟩
    · obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup (show z / 2 < (⨆ a, err i a) from half_lt_self hz)
      exact ⟨a, fun b => by linarith only [le b, ha, le_max_left (err i a) 0]⟩
  choose a ha using aux
  let r (i) := max (err i (a i)) 0
  have hr : Negligible s.M (U.cls r) := by
    by_cases hp : ∀ᶠ i in U.f, P i (a i)
    · apply Negligible.mono (h a hp)
      apply leO_of_le
      · ultra with i; exact le_max_right ..
      ultra [hp] with i hi
      dsimp [r, err]
      rw [ite_eq_left hi]
      exact max_le_max (min_le_right ..) le_rfl
    · rw [show U.cls r = 0 by
        ultra [Ultrafilter.eventually_not.mpr hp] with i hi
        simp [r, err, hi]]
      exact negligible_zero
  have hr' : Negligible s.M (U.cls fun i => r i + r i) := by
    rw [show U.cls (fun i => r i + r i) = U.cls r + U.cls r by ultra with i; rfl]
    exact hr.add hr
  refine ⟨_, hr', fun _ => add_nonneg (le_max_right ..) (le_max_right ..), ?_⟩
  have hsmall : U.cls (fun i => r i + r i) < 1 := by
    apply lt_of_le_of_lt (le_abs_self _)
    simpa using LtO.abs_lt hr'.infinitesimal
  ultra [hsmall] with i hi
  intro b hb
  have hle : min 1 (f i b - g i b) ≤ r i + r i := by
    simpa only [r, err, ite_eq_left hb] using ha i b
  exact sub_le_iff_le_add'.mp ((min_le_iff.mp hle).resolve_left hi.not_ge)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame
