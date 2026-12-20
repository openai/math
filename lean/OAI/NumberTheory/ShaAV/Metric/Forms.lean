module
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.Metric.Slack
public import OAI.NumberTheory.ShaAV.AV.Act
import OAI.NumberTheory.ShaAV.PV.Basepoint
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Adelic bounds on systems of forms

For a finite family of algebraic forms of degree d on X, the supremum
of their values is bounded by a slack times size^d. If the system has
no base point the reverse holds up to slack. We use the Nullstellensatz
to write a high power of any coordinate as a combination of the forms.
To descend, take an independent subset of the spanning family and
observe that the expansion coefficients are fixed, hence algebraic.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness
open scoped Pointwise

namespace SAV.PV

variable (X : PV)

/-- Extend a bound from a family of algebraic functions to an algebraic
function in their span. -/
lemma bound_of_span (s : Set (X → ℂ))
    (hs : ∀ f ∈ s, ∀ g, Fixes g alg → X.gal g f = f)
    (B : World → X → ℝ) (hB : ∀ w x, 0 ≤ B w x)
    (hb : ∀ f ∈ s, ∀ w x, w.v (f x) ≤ B w x)
    (F : X → ℂ) (hF : F ∈ Submodule.span ℂ s)
    (hf : ∀ g, Fixes g alg → X.gal g F = F) :
    ∃ c : Slack, ∀ w x, w.v (F x) ≤ c w * B w x := by
  obtain ⟨s', hs', hF⟩ := Submodule.mem_span_finite_of_mem_span hF
  obtain ⟨t, ht, he, hi⟩ := exists_linearIndependent ℂ (s' : Set (X → ℂ))
  letI : Fintype t := (s'.finite_toSet.subset ht).fintype
  have ht' (i : t) : i.val ∈ s := hs' (ht i.property)
  rw [← he, ← Subtype.range_val (s := t), Submodule.mem_span_range_iff_exists_fun] at hF
  obtain ⟨a, rfl⟩ := hF
  have ha (i : t) : a i ∈ alg := by
    refine mem_iff_fixed.mpr fun g hg => ?_
    exact Fintype.linearIndependent_iffₛ.mp hi (fun j => g (a j)) a
      (by simpa only [map_sum, gal_smul, fun j => hs _ (ht' j) g hg] using hf g hg) i
  obtain ⟨c, hc⟩ := Slack.exists_majorant_v_finite ha
  refine ⟨Slack.arch (Fintype.card t) * c, fun w x => ?_⟩
  rw [Slack.mul_apply, Finset.sum_apply, mul_assoc]
  refine (w.v_sum _ _ (mul_nonneg (c.nonneg w) (hB w x)) ?_).trans ?_
  · intro i _
    rw [Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_le_mul (hc w i) (hb _ (ht' i) w x) (w.v.nonneg _) (c.nonneg w)
  · rw [Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (Slack.loss_le_arch ..)
      (mul_nonneg (c.nonneg w) (hB w x))

variable (hX : X.Defined alg) {d : ℕ}
include hX

private lemma coord_pow_bound {f : X → ℂ} (hf : f ∈ Set.range X.var ^ d) :
    (∀ g, Fixes g alg → X.gal g f = f) ∧
    ∀ w x, w.v (f x) ≤ X.size w x ^ d := by
  induction d generalizing f with
  | zero =>
    rw [pow_zero, Set.mem_one] at hf
    simp [hf]
  | succ d ih =>
    rw [pow_succ, Set.mem_mul] at hf
    obtain ⟨f, hf, _, ⟨i,rfl⟩, rfl⟩ := hf
    exact ⟨fun g hg => by rw [map_mul, (ih hf).1 g hg, (hX hg).gal_var],
      fun w x => by
        rw [Pi.mul_apply, map_mul, pow_succ]
        exact mul_le_mul ((ih hf).2 w x) (X.le_size w x i) (w.v.nonneg _)
          (pow_nonneg (X.size_pos w x).le d)⟩

lemma form_bound {f : X → ℂ} (hf : f ∈ X.forms d)
    (ha : ∀ g, Fixes g alg → X.gal g f = f) :
    ∃ c : Slack, ∀ w x, w.v (f x) ≤ c w * X.size w x ^ d := by
  rw [← X.forms_pow, X.forms_one, Submodule.span_pow] at hf
  exact X.bound_of_span _ (fun _ h => (X.coord_pow_bound hX h).1)
    _ (fun w x => pow_nonneg (X.size_pos w x).le d)
    (fun _ h => (X.coord_pow_bound hX h).2) _ hf ha

variable {ι : Type*} [Finite ι] (f : ι → X → ℂ)
  (hf : ∀ i, f i ∈ X.forms d)
  (ha : ∀ i g, Fixes g alg → X.gal g (f i) = f i)

include hf ha

lemma form_sup_upper :
    ∃ c : Slack, ∀ w x, w.sup (fun i => f i x) ≤ c w * X.size w x ^ d := by
  choose c hc using fun i => X.form_bound hX (hf i) (ha i)
  obtain ⟨c', hc'⟩ := Slack.uniform c
  refine ⟨c', fun w x => ?_⟩
  have h0 := pow_nonneg (X.size_pos w x).le d
  exact w.sup_le (mul_nonneg (c'.nonneg _) h0) fun i =>
    (hc i w x).trans (mul_le_mul_of_nonneg_right (hc' i w) h0)

/-- Adelic projective Nullstellensatz. -/
lemma form_sup_lower (hbase : ∀ x, ∃ i, f i x ≠ 0) :
    ∃ c : Slack, ∀ w x, X.size w x ^ d ≤ c w * w.sup (fun i => f i x) := by
  obtain ⟨n, hn⟩ := (X.eventually_mul_forms_eq (d := d)
    (Submodule.span ℂ (Set.range f))
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hf i))
    (fun x => by
      obtain ⟨i, hi⟩ := hbase x
      exact ⟨f i, Submodule.subset_span (Set.mem_range_self _), hi⟩)).exists
  rw [← X.forms_pow n, X.forms_one, Submodule.span_pow, Submodule.span_mul_span] at hn
  let B (w : World) (x : X) := w.sup (fun i => f i x) * X.size w x ^ n
  have h (j : X.ι) : ∃ c : Slack, ∀ w x,
      w.v ((X.var j ^ (d+n)) x) ≤ c w * B w x := by
    refine X.bound_of_span (Set.range f * Set.range X.var ^ n) ?_ B ?_ ?_ _ ?_ ?_
    · simp only [Set.mem_mul]
      rintro _ ⟨_, ⟨i,rfl⟩, F, hF, rfl⟩ g hg
      rw [map_mul, ha i g hg, (X.coord_pow_bound hX hF).1 g hg]
    · exact fun w x => mul_nonneg (w.sup_nonneg _) (pow_nonneg (X.size_pos w x).le n)
    · simp only [Set.mem_mul]
      rintro _ ⟨_, ⟨i,rfl⟩, F, hF, rfl⟩ w x
      rw [Pi.mul_apply, map_mul]
      exact mul_le_mul (w.le_sup (fun i => f i x) i) ((X.coord_pow_bound hX hF).2 w x)
        (w.v.nonneg _) (w.sup_nonneg _)
    · rw [hn]
      simpa only [one_mul] using X.pow_mem (X.var_mem j) (d+n)
    · exact fun g hg => by rw [map_pow, (hX hg).gal_var]
  choose c hc using h
  obtain ⟨c', hc'⟩ := Slack.uniform c
  refine ⟨c', fun w x => ?_⟩
  obtain ⟨j, hj⟩ := X.exists_peak w x
  have hh := hc j w x
  change w.v ((X.coord x j) ^ (d+n)) ≤ c j w * (_ * X.size w x ^ n) at hh
  rw [map_pow, hj.eq, pow_add] at hh
  mist only [hh, hc' j w, pow_pos (X.size_pos w x) n]

end SAV.PV
