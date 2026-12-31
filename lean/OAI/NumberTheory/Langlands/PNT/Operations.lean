module

public import OAI.NumberTheory.Langlands.PNT.Rate.Error
import Mathlib.Analysis.Normed.Operator.Basic

/-! Operations on prime laws. -/

public section

namespace OAI.NumberTheory.Langlands.PNT
open Real Filter

variable {ι κ E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : Size ι} {w v : ι → E} {d e : E}

theorem hasSharpPNT_iff :
    HasSharpPNT S w d ↔
    ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
      ‖S.theta w X - X • d‖ ≤ C * √X * (1 + log X) ^ 2 :=
  Rate.sharp_controls_iff _

namespace HasPrimeLaw

variable {r : Rate}

lemma controls (h : HasPrimeLaw r S w d) :
    r.Controls (fun X => ‖S.theta w X - X • d‖) := h

lemma std (h : HasPrimeLaw r S w d) : HasPNT S w d :=
  h.controls.std

lemma of_sharp (h : HasSharpPNT S w d) (r : Rate) : HasPrimeLaw r S w d :=
  h.controls.of_sharp _

lemma zero (r : Rate) (S : Size ι) : HasPrimeLaw r S (fun _ => (0 : E)) 0 := by
  refine (Rate.Controls.zero r).mono ?_
  simp [Size.theta]

lemma add (hw : HasPrimeLaw r S w d) (hv : HasPrimeLaw r S v e) :
    HasPrimeLaw r S (fun i => w i + v i) (d+e) := by
  refine (hw.controls.add hv.controls).mono ?_
  intro X _
  simp only [Size.theta, smul_add, Finset.sum_add_distrib]
  rw [add_sub_add_comm]
  exact norm_add_le ..

lemma sum {s : Finset κ} {w : κ → ι → E} {d : κ → E}
    (h : ∀ j ∈ s, HasPrimeLaw r S (w j) (d j)) :
    HasPrimeLaw r S (fun i => ∑ j ∈ s, w j i) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

lemma map (h : HasPrimeLaw r S w d) (f : E →L[ℝ] F) :
    HasPrimeLaw r S (fun i => f (w i)) (f d) := by
  refine (h.controls.const_mul (norm_nonneg f)).mono ?_
  intro X _
  simpa [Size.theta] using f.le_opNorm (S.theta w X - X • d)

lemma smul (h : HasPrimeLaw r S w d) (c : ℝ) :
    HasPrimeLaw r S (fun i => c • w i) (c • d) :=
  h.map (c • ContinuousLinearMap.id ℝ E)

/-- Transfer a prime theorem along a comparison of cumulative sums. -/
lemma transfer {T : Size κ} {v : κ → E}
    (h : HasPrimeLaw r S w d)
    (h' : r.Controls (fun X => ‖T.theta v X - S.theta w X‖)) :
    HasPrimeLaw r T v d := by
  refine (h'.add h.controls).mono ?_
  exact fun _ _ => norm_sub_le_norm_sub_add_norm_sub ..

lemma of_theta_eq {T : Size κ} {v : κ → E}
    (h : HasPrimeLaw r S w d)
    (h' : ∀ X : ℝ, 1 ≤ X → T.theta v X = S.theta w X) :
    HasPrimeLaw r T v d := by
  refine h.transfer ((Rate.Controls.zero r).mono ?_)
  intro X hX
  simp [h' _ hX]

lemma congr_cofinite (h : HasPrimeLaw r S w d)
    (h' : v =ᶠ[cofinite] w) : HasPrimeLaw r S v d := by
  classical
  have hf : {i | ¬ v i = w i}.Finite := h'
  let s := hf.toFinset
  let f (i : ι) := S.L i • v i - S.L i • w i
  refine h.transfer (Rate.Controls.bounded r (∑ i ∈ s, ‖f i‖) ?_)
  intro X _
  rw [Size.theta, Size.theta, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ f).trans ?_
  have he : ∑ i ∈ S.through X ∩ s, ‖f i‖ = ∑ i ∈ S.through X, ‖f i‖ := by
    refine Finset.sum_subset Finset.inter_subset_left ?_
    intro i hi hi'
    have hm : i ∉ s := fun hm => hi' (Finset.mem_inter.mpr ⟨hi, hm⟩)
    simp [s] at hm
    simp [f, hm]
  rw [← he]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    (fun _ _ _ => norm_nonneg _)

lemma excluding (h : HasPrimeLaw r S w d) {s : Set ι} (hs : s.Finite) :
    HasPrimeLaw r S (sᶜ.indicator w) d := by
  apply h.congr_cofinite
  have he : ∀ᶠ i in cofinite, i ∈ sᶜ := by
    change (sᶜ)ᶜ.Finite
    simpa
  exact he.mono fun _ hi => Set.indicator_of_mem hi _

end HasPrimeLaw

end OAI.NumberTheory.Langlands.PNT
