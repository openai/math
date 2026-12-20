module

public import OAI.NumberTheory.ShaAV.Analytic.Lipschitz

/-!
# Taylor series at a point
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

/-- A convergent series expansion on a neighborhood of a point. -/
def HasSeriesAt (w : World) (f : (ι → ℂ) → ℂ) (x : ι → ℂ) (F : MvPowerSeries ι ℂ) :=
  ∃ a : ℝ, 0 < a ∧ w.HasSeries (fun _ => a) (fun y => f (x + y)) F

@[simp] lemma seriesAt_zero_arg (w : World) (f : (ι → ℂ) → ℂ) :
    w.seriesAt f 0 = w.series f := by simp [seriesAt]

lemma HasSeriesAt.constantCoeff (hf : w.HasSeriesAt f x F) :
    constantCoeff F = f x := by
  obtain ⟨_, ha, h⟩ := hf
  simpa using h.constantCoeff (fun _ => ha)

lemma HasSeriesAt.congr (hf : w.HasSeriesAt f x F) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ w.disc (fun _ => a), f (x + y) = g (x + y)) :
    w.HasSeriesAt g x F := by
  obtain ⟨b, hb, hf⟩ := hf
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_right _ _)).congr
    fun _ hy => h _ (w.disc_mono (fun _ => min_le_left _ _) hy)⟩

lemma HasSeriesAt.unique [Finite ι]
    (hf : w.HasSeriesAt f x F) (hg : w.HasSeriesAt f x G) : F = G := by
  obtain ⟨_, ha, hf⟩ := hf
  obtain ⟨_, hb, hg⟩ := hg
  exact hf.unique_of_disc hg (fun _ => ha) (fun _ => hb)

section
variable [Finite ι]

lemma HasSeriesAt.analyticAt (hf : w.HasSeriesAt f x F) : w.AnalyticAt f x := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.analytic⟩

lemma AnalyticAt.hasSeriesAt (hf : w.AnalyticAt f x) :
    w.HasSeriesAt f x (w.seriesAt f x) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.hasSeries⟩

lemma HasSeriesAt.seriesAt_eq (hf : w.HasSeriesAt f x F) :
    w.seriesAt f x = F :=
  hf.analyticAt.hasSeriesAt.unique hf

lemma hasSeriesAt_iff :
    w.HasSeriesAt f x F ↔ w.AnalyticAt f x ∧ w.seriesAt f x = F :=
  ⟨fun hf => ⟨hf.analyticAt, hf.seriesAt_eq⟩, by rintro ⟨hf, rfl⟩; exact hf.hasSeriesAt⟩

lemma HasSeries.hasSeriesAt_zero (hf : w.HasSeries r f F) (hr : ∀ i, 0 < r i) :
    w.HasSeriesAt f 0 F :=
  hasSeriesAt_iff.mpr ⟨hf.analytic.analyticAt (w.zero_mem_disc hr),
    by simpa using hf.series_eq hr⟩

lemma AnalyticAt.constantCoeff_seriesAt (hf : w.AnalyticAt f x) :
    constantCoeff (w.seriesAt f x) = f x :=
  hf.hasSeriesAt.constantCoeff

lemma AnalyticAt.congr (hf : w.AnalyticAt f x) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ w.disc (fun _ => a), f (x + y) = g (x + y)) :
    w.AnalyticAt g x :=
  (hf.hasSeriesAt.congr ha h).analyticAt

lemma AnalyticAt.seriesAt_congr (hf : w.AnalyticAt f x) {a : ℝ} (ha : 0 < a)
    (h : ∀ y ∈ w.disc (fun _ => a), f (x + y) = g (x + y)) :
    w.seriesAt f x = w.seriesAt g x :=
  (hf.hasSeriesAt.congr ha h).seriesAt_eq.symm

lemma seriesAt_eq_iff (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.seriesAt f x = w.seriesAt g x ↔
      ∃ a : ℝ, 0 < a ∧ ∀ y ∈ w.disc (fun _ => a), f (x + y) = g (x + y) := by
  constructor
  · intro h
    obtain ⟨a, ha, ha'⟩ := hf.hasSeriesAt
    obtain ⟨b, hb, hb'⟩ := hg.hasSeriesAt
    refine ⟨min a b, lt_min ha hb, fun y hy => ?_⟩
    rw [← ha'.sum_eq (w.disc_mono (fun _ => min_le_left _ _) hy),
      ← hb'.sum_eq (w.disc_mono (fun _ => min_le_right _ _) hy), h]
  · rintro ⟨_, ha, h⟩
    exact hf.seriesAt_congr ha h

end

/-! ### Elementary expansions -/

section
variable (w x)

lemma hasSeriesAt_C (c : ℂ) : w.HasSeriesAt (fun _ => c) x (C c) :=
  ⟨1, zero_lt_one, w.hasSeries_C _ _⟩

lemma hasSeriesAt_apply (i : ι) :
    w.HasSeriesAt (fun y => y i) x (C (x i) + X i) :=
  ⟨1, zero_lt_one, (w.hasSeries_C _ _).add (w.hasSeries_X _ _)⟩

lemma hasSeriesAt_zero : w.HasSeriesAt (fun _ => 0) x 0 :=
  ⟨1, zero_lt_one, w.hasSeries_zero _⟩

lemma hasSeriesAt_one : w.HasSeriesAt (fun _ => 1) x 1 :=
  ⟨1, zero_lt_one, w.hasSeries_one _⟩

variable [Finite ι]

lemma analyticAt_const (c : ℂ) : w.AnalyticAt (fun _ => c) x :=
  (w.hasSeriesAt_C x c).analyticAt

lemma analyticAt_apply (i : ι) : w.AnalyticAt (fun y => y i) x :=
  (w.hasSeriesAt_apply x i).analyticAt

lemma seriesAt_const (c : ℂ) : w.seriesAt (fun _ => c) x = C c :=
  (w.hasSeriesAt_C x c).seriesAt_eq

lemma seriesAt_apply (i : ι) : w.seriesAt (fun y => y i) x = C (x i) + X i :=
  (w.hasSeriesAt_apply x i).seriesAt_eq

lemma series_const (c : ℂ) : w.series (fun _ : ι → ℂ => c) = C c := by
  simpa using w.seriesAt_const (0 : ι → ℂ) c

lemma series_apply (i : ι) : w.series (fun y => y i) = X i := by
  simpa using w.seriesAt_apply 0 i

end

/-! ### Algebra -/

lemma HasSeriesAt.neg (hf : w.HasSeriesAt f x F) :
    w.HasSeriesAt (fun y => -f y) x (-F) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.neg⟩

lemma AnalyticAt.neg [Finite ι] (hf : w.AnalyticAt f x) :
    w.AnalyticAt (fun y => -f y) x :=
  (hf.hasSeriesAt.neg).analyticAt

lemma AnalyticAt.seriesAt_neg [Finite ι] (hf : w.AnalyticAt f x) :
    w.seriesAt (fun y => -f y) x = -w.seriesAt f x :=
  (hf.hasSeriesAt.neg).seriesAt_eq

lemma HasSeriesAt.add (hf : w.HasSeriesAt f x F) (hg : w.HasSeriesAt g x G) :
    w.HasSeriesAt (fun y => f y + g y) x (F + G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_left _ _)).add
    (hg.restrict (fun _ => min_le_right _ _))⟩

lemma AnalyticAt.add [Finite ι] (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.AnalyticAt (fun y => f y + g y) x :=
  (hf.hasSeriesAt.add hg.hasSeriesAt).analyticAt

lemma AnalyticAt.seriesAt_add [Finite ι] (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.seriesAt (fun y => f y + g y) x = w.seriesAt f x + w.seriesAt g x :=
  (hf.hasSeriesAt.add hg.hasSeriesAt).seriesAt_eq

lemma HasSeriesAt.sub (hf : w.HasSeriesAt f x F) (hg : w.HasSeriesAt g x G) :
    w.HasSeriesAt (fun y => f y - g y) x (F - G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_left _ _)).sub
    (hg.restrict (fun _ => min_le_right _ _))⟩

lemma AnalyticAt.sub [Finite ι] (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.AnalyticAt (fun y => f y - g y) x :=
  (hf.hasSeriesAt.sub hg.hasSeriesAt).analyticAt

lemma AnalyticAt.seriesAt_sub [Finite ι] (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.seriesAt (fun y => f y - g y) x = w.seriesAt f x - w.seriesAt g x :=
  (hf.hasSeriesAt.sub hg.hasSeriesAt).seriesAt_eq

lemma HasSeriesAt.mul [Finite ι] (hf : w.HasSeriesAt f x F) (hg : w.HasSeriesAt g x G) :
    w.HasSeriesAt (fun y => f y * g y) x (F * G) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  exact ⟨min a b, lt_min ha hb, (hf.restrict (fun _ => min_le_left _ _)).mul
    (hg.restrict (fun _ => min_le_right _ _))⟩

lemma AnalyticAt.mul [Finite ι] (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.AnalyticAt (fun y => f y * g y) x :=
  (hf.hasSeriesAt.mul hg.hasSeriesAt).analyticAt

lemma AnalyticAt.seriesAt_mul [Finite ι] (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x) :
    w.seriesAt (fun y => f y * g y) x = w.seriesAt f x * w.seriesAt g x :=
  (hf.hasSeriesAt.mul hg.hasSeriesAt).seriesAt_eq

lemma HasSeriesAt.pow [Finite ι] (hf : w.HasSeriesAt f x F) (n : ℕ) :
    w.HasSeriesAt (fun y => f y ^ n) x (F ^ n) := by
  obtain ⟨a, ha, hf⟩ := hf
  exact ⟨a, ha, hf.pow n⟩

lemma AnalyticAt.pow [Finite ι] (hf : w.AnalyticAt f x) (n : ℕ) :
    w.AnalyticAt (fun y => f y ^ n) x :=
  (hf.hasSeriesAt.pow n).analyticAt

lemma AnalyticAt.seriesAt_pow [Finite ι] (hf : w.AnalyticAt f x) (n : ℕ) :
    w.seriesAt (fun y => f y ^ n) x = w.seriesAt f x ^ n :=
  (hf.hasSeriesAt.pow n).seriesAt_eq

variable [Finite ι]

lemma HasSeriesAt.inv (hf : w.HasSeriesAt f x F) (hn : f x ≠ 0) :
    w.HasSeriesAt (fun y => (f y)⁻¹) x F⁻¹ := by
  have hpos : 0 < w.v (f x) := by simpa using hn
  obtain ⟨a, ha, ha'⟩ := hf.analyticAt.continuous_add hpos
  obtain ⟨b, hb, hf⟩ := hf
  exact ⟨min a b, lt_min ha hb,
    (hf.restrict (fun _ => min_le_right _ _)).inv_near
      (fun _ hy => ha' _ (w.disc_mono (fun _ => min_le_left _ _) hy))⟩

lemma AnalyticAt.inv (hf : w.AnalyticAt f x) (hn : f x ≠ 0) :
    w.AnalyticAt (fun y => (f y)⁻¹) x :=
  (hf.hasSeriesAt.inv hn).analyticAt

lemma AnalyticAt.seriesAt_inv (hf : w.AnalyticAt f x) (hn : f x ≠ 0) :
    w.seriesAt (fun y => (f y)⁻¹) x = (w.seriesAt f x)⁻¹ :=
  (hf.hasSeriesAt.inv hn).seriesAt_eq

lemma HasSeriesAt.div (hf : w.HasSeriesAt f x F) (hg : w.HasSeriesAt g x G)
    (hn : g x ≠ 0) :
    w.HasSeriesAt (fun y => f y / g y) x (F * G⁻¹) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

lemma AnalyticAt.div (hf : w.AnalyticAt f x) (hg : w.AnalyticAt g x)
    (hn : g x ≠ 0) :
    w.AnalyticAt (fun y => f y / g y) x :=
  (hf.hasSeriesAt.div hg.hasSeriesAt hn).analyticAt

variable {κ : Type*}
  {u : κ → (ι → ℂ) → ℂ} {U : κ → MvPowerSeries ι ℂ}

omit [Finite ι] in
lemma hasSeriesAt_sum (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, w.HasSeriesAt (u i) x (U i)) :
    w.HasSeriesAt (fun y => ∑ i ∈ s, u i y) x (∑ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.hasSeriesAt_zero x
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma analyticAt_sum (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, w.AnalyticAt (u i) x) :
    w.AnalyticAt (fun y => ∑ i ∈ s, u i y) x :=
  (w.hasSeriesAt_sum s fun i hi => (h i hi).hasSeriesAt).analyticAt

lemma seriesAt_sum (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, w.AnalyticAt (u i) x) :
    w.seriesAt (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, w.seriesAt (u i) x :=
  (w.hasSeriesAt_sum s fun i hi => (h i hi).hasSeriesAt).seriesAt_eq

lemma hasSeriesAt_prod (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, w.HasSeriesAt (u i) x (U i)) :
    w.HasSeriesAt (fun y => ∏ i ∈ s, u i y) x (∏ i ∈ s, U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w.hasSeriesAt_one x
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))

lemma analyticAt_prod (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, w.AnalyticAt (u i) x) :
    w.AnalyticAt (fun y => ∏ i ∈ s, u i y) x :=
  (w.hasSeriesAt_prod s fun i hi => (h i hi).hasSeriesAt).analyticAt

lemma seriesAt_prod (w : World) (s : Finset κ)
    (h : ∀ i ∈ s, w.AnalyticAt (u i) x) :
    w.seriesAt (fun y => ∏ i ∈ s, u i y) x = ∏ i ∈ s, w.seriesAt (u i) x :=
  (w.hasSeriesAt_prod s fun i hi => (h i hi).hasSeriesAt).seriesAt_eq

lemma hasSeriesAt_aeval (w : World) (p : MvPolynomial κ ℂ)
    (h : ∀ i, w.HasSeriesAt (u i) x (U i)) :
    w.HasSeriesAt (fun y => p.eval (fun i => u i y)) x (p.aeval U) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact w.hasSeriesAt_C x c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    exact hp.mul (h i)

lemma analyticAt_eval (w : World) (p : MvPolynomial κ ℂ)
    (h : ∀ i, w.AnalyticAt (u i) x) :
    w.AnalyticAt (fun y => p.eval (fun i => u i y)) x :=
  (w.hasSeriesAt_aeval p fun i => (h i).hasSeriesAt).analyticAt

lemma seriesAt_eval (w : World) (p : MvPolynomial κ ℂ)
    (h : ∀ i, w.AnalyticAt (u i) x) :
    w.seriesAt (fun y => p.eval (fun i => u i y)) x =
      p.aeval (fun i => w.seriesAt (u i) x) :=
  (w.hasSeriesAt_aeval p fun i => (h i).hasSeriesAt).seriesAt_eq

lemma analyticAt_poly (w : World) (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    w.AnalyticAt (fun y => p.eval y) x :=
  w.analyticAt_eval p (fun i => w.analyticAt_apply x i)

omit [Finite ι] in
lemma AnalyticAt.translate (hf : w.AnalyticAt f x) (a : ι → ℂ) :
    w.AnalyticAt (fun y => f (a + y)) (x - a) := by
  simpa [AnalyticAt, ← add_assoc] using hf

lemma AnalyticAt.eventually (hf : w.AnalyticAt f x) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ w.disc (fun _ => a), w.AnalyticAt f (x + y) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨a, ha, fun y hy => ?_⟩
  simpa [AnalyticAt, add_assoc] using hf.analyticAt hy

/-! ### Local composition -/

variable [Finite κ] {v : (κ → ℂ) → ℂ} {V : MvPowerSeries κ ℂ}

lemma local_series_small (h : ∀ i, w.HasSeriesAt (u i) x (U i))
    {b : κ → ℝ} (hb : ∀ i, 0 < b i) :
    ∃ a : ℝ, 0 < a ∧
      (∀ i, w.HasSeries (fun _ => a) (fun y => u i (x + y)) (U i)) ∧
      ∀ y ∈ w.disc (fun _ => a), (fun i => u i (x + y) - u i x) ∈ w.disc b := by
  choose r hr hr' using fun i => h i
  choose s hs hs' using fun i => (h i).analyticAt.continuous_add (hb i)
  obtain ⟨a, ha, ha'⟩ := exists_pos_lt fun i => lt_min (hr i) (hs i)
  exact ⟨a, ha, fun i => (hr' i).restrict (fun _ => (lt_min_iff.mp (ha' i)).1.le),
    fun y hy i => hs' i y (fun j => (hy j).trans (lt_min_iff.mp (ha' i)).2)⟩

lemma HasSeriesAt.comp (hv : w.HasSeriesAt v (fun i => u i x) V)
    (hu : ∀ i, w.HasSeriesAt (u i) x (U i)) :
    w.HasSeriesAt (fun y => v (fun i => u i y)) x
      (subst (fun i => U i - C (u i x)) V) := by
  obtain ⟨b, hb, hv⟩ := hv
  obtain ⟨a, ha, h, hmap⟩ := local_series_small hu (fun _ => hb)
  have hc (i) : MvPowerSeries.constantCoeff (U i - C (u i x)) = 0 := by
    simp [(hu i).constantCoeff]
  refine ⟨a, ha, (hv.subst (fun i => (h i).sub (w.hasSeries_C _ _)) hc hmap).congr fun y _ => ?_⟩
  change v _ = v _
  congr 1
  ext i
  simp

lemma AnalyticAt.comp (hv : w.AnalyticAt v (fun i => u i x))
    (hu : ∀ i, w.AnalyticAt (u i) x) :
    w.AnalyticAt (fun y => v (fun i => u i y)) x :=
  (hv.hasSeriesAt.comp (fun i => (hu i).hasSeriesAt)).analyticAt

lemma AnalyticAt.seriesAt_comp (hv : w.AnalyticAt v (fun i => u i x))
    (hu : ∀ i, w.AnalyticAt (u i) x) :
    w.seriesAt (fun y => v (fun i => u i y)) x =
      subst (fun i => w.seriesAt (u i) x - C (u i x)) (w.seriesAt v (fun i => u i x)) :=
  (hv.hasSeriesAt.comp (fun i => (hu i).hasSeriesAt)).seriesAt_eq

end OAI.NumberTheory.RankCircuits.EC.World
