module

public import OAI.NumberTheory.Transcendence.MumfordTate.D.Planes
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Clouds
import OAI.NumberTheory.Transcendence.Compiler.Samples

/-!
# The good interpolation on parallel hyperplanes

For paper 1 §D.2. We use all coordinates, with a full grid after calibration.
The cost is at most exponential at the chosen scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.D

open Matrix L Compiler ExpScale Filter Real

variable {ι : Type*} (s : ExpScale ι)
variable {B : Type} [Fintype B]

private lemma upper {E : Type*} [Norm E] {f : ι → E} (h : s.Mild f) :
    ∀ᶠ x in (atTop : Filter ℝ) ×ˢ (s.U : Filter ι), ‖f x.2‖ ≤ exp (x.1 * s.B x.2) := by
  obtain ⟨c, _, hc⟩ := s.mild_iff.mp h
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop c), tendsto_snd.eventually hc,
    tendsto_snd.eventually (s.tendsto.eventually (eventually_ge_atTop 0))] with ⟨b, i⟩ h1 h2 h3
  exact h2.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h1 h3))

private lemma lower {E : Type*} [Norm E] {f : ι → E} (h : ¬ s.Tiny f) :
    ∀ᶠ x in (atTop : Filter ℝ) ×ˢ (s.U : Filter ι), exp (-(x.1 * s.B x.2)) ≤ ‖f x.2‖ := by
  obtain ⟨c, _, hc⟩ := s.not_tiny_iff.mp h
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop c), tendsto_snd.eventually hc,
    tendsto_snd.eventually (s.tendsto.eventually (eventually_ge_atTop 0))] with ⟨b, i⟩ h1 h2 h3
  rw [neg_mul] at h2
  exact le_trans (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h1 h3))) h2

private lemma exists_uniform_tame {J : Type} [Finite J]
    (z : ι → J → ℂ)
    (hz : ∀ j, s.Mild fun i => z i j)
    (hs : ∀ j j', j ≠ j' → ¬s.Tiny fun i => z i j - z i j') :
    ∀ᶠ x in (atTop : Filter ℝ) ×ˢ (s.U : Filter ι), Grid.Tame (x.1 * s.B x.2) (z x.2) := by
  filter_upwards [eventually_all.mpr fun j => upper s (hz j),
    eventually_all.mpr fun j => eventually_all.mpr fun j' => eventually_all.mpr fun h =>
      lower s (hs j j' h),
    tendsto_fst.eventually (eventually_ge_atTop 0),
    tendsto_snd.eventually (s.tendsto.eventually (eventually_ge_atTop 0))]
    with _ h1 h2 h3 h4
  exact ⟨mul_nonneg h3 h4, h1, h2⟩

variable [DecidableEq B]

lemma resolves_at_grid {J : Type} [Fintype J]
    {d : ℕ} (hd : d < Fintype.card J)
    (w : ι → (B → J) → B → ℂ)
    (z : ι → B → J → ℂ)
    (hz : ∀ b j, s.Mild fun i => z i b j)
    (hs : ∀ b j j', j ≠ j' → ¬s.Tiny fun i => z i b j - z i b j')
    (M : ι → Matrix B B ℂ)
    (hm : ∀ a b, s.Mild fun i => M i a b)
    (he : ∀ᶠ i in s.U, ∀ j b, (M i *ᵥ w i j) b = z i b (j b)) :
    ∃ c, ∀ᶠ i in s.U, Samples.Resolves d (c * s.B i) (w i) := by
  obtain ⟨c, hc, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((eventually_all.mpr fun b => exists_uniform_tame s _ (hz b) (hs b)).and
      (eventually_all.mpr fun a => eventually_all.mpr fun b => upper s (hm a b))).curry).exists
  let D : ℝ := Fintype.card B
  refine ⟨D * (((d : ℝ) + 1) * (2 * c + 3)) + D * d * (c + D), ?_⟩
  filter_upwards [h, he, s.tendsto.eventually (eventually_ge_atTop 1)] with i ⟨hzi, hmi⟩ hei hB

  have hg := Samples.resolves_grid hzi hd
  rw [show (fun j b => z i b (j b)) = (fun j => M i *ᵥ w i j + 0) by ext; simp [hei]] at hg
  refine (hg.of_affine _ _ (by positivity) hmi (by simp [exp_nonneg])).mono ?_
  calc
    _ ≤ D * (((d : ℝ) + 1) * (2 * (c * s.B i) + 3 * s.B i)) + D * d * (c * s.B i + D * s.B i) := by
      unfold D
      gcongr <;> exact le_mul_of_one_le_right (by positivity) hB
    _ = _ := by ring

variable (P : GL B ℂ) (K : AddSubgroup (B → QZ))

lemma good_graph
    (f : ι → B → ℂ) (hf : s.Mild f)
    (hK : ∀ v : B → ℚ, P.val *ᵥ (fun b => (v b : ℂ)) ∈ flat s f → QZ.mk ∘ v ∈ K)
    (p : B) (hp : ¬s.Tiny fun i => f i p)
    (a : ℝ) (ha : 1 ≤ a) (k : ℕ) (hk : 1 ≤ k)
    (L : Fin k → B → QZ) (sep : ∀ i j, L i - L j ∈ K → i = j) :
    ∃ c, ∀ᶠ i in s.U, Good P a 0 k (fun w : B → Fin k => L (w p))
      (graph p (f i)) (c * s.B i) := by
  let d j := pick 0 ∘ L j
  let y j := P.val *ᵥ (fun b => (d j b : ℂ))
  let x (w : B → Fin k) b := ((w b).val : ℂ) - y (w p) b
  let W i w := samplePt P (d (w p)) (graph p (f i) *ᵥ x w)
  suffices ∃ c, ∀ᶠ i in s.U, Samples.Resolves (k - 1) (c * s.B i) (W i) by
    obtain ⟨c, h⟩ := this
    obtain ⟨r, _, hr⟩ := s.mild_iff.mp (s.mild_const x)
    refine ⟨max c r, ?_⟩
    filter_upwards [h, hr, s.tendsto.eventually (eventually_ge_atTop 0)] with i hi hri hB

    exact ⟨fun w => d (w p), x, fun _ _ => (isLift_pick ..).mono ha, fun w =>
      (norm_le_pi_norm x w).trans (hri.trans (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_max_right ..) hB))),
      hi.mono (mul_le_mul_of_nonneg_right (le_max_left ..) hB)⟩
  refine resolves_at_grid s (by rw [Fintype.card_fin]; omega) _
    (fun i b j => if b = p then f i ⬝ᵥ y j else (j.val : ℂ)) ?_ ?_
    (fun i => updateRow 1 p (f i) * P.val) ?_ ?_
  · intro b j
    by_cases h : b = p
    · simp only [ite_eq_left h]
      exact mild_sum fun u _ => (hf.apply u).mul (s.mild_const _)
    · simp only [ite_eq_right h]
      exact s.mild_const _
  · intro b j j' hj
    by_cases h : b = p
    · simp only [ite_eq_left h, ← dotProduct_sub, ← mem_flat]
      intro ht
      refine hj (sep _ _ ?_)
      rw [show L j - L j' = QZ.mk ∘ (d j - d j') by ext; simp [d]]
      apply hK
      rwa [show (fun b => ((d j - d j') b : ℂ)) =
        (fun b => (d j b : ℂ)) - (fun b => (d j' b : ℂ)) by ext; simp, mulVec_sub]
    · simpa [h, tiny_const, sub_eq_zero] using Fin.val_injective.ne hj

  · intro a b
    simp only [Matrix.mul_apply, updateRow_apply]
    refine mild_sum fun u _ => Mild.mul ?_ (s.mild_const _)
    by_cases h : a = p
    · simpa only [ite_eq_left h] using hf.apply u
    · simp only [ite_eq_right h]
      exact s.mild_const _
  · filter_upwards [s.ne_zero_of_not_tiny hp] with i hi
    intro w b
    have hW : P.val *ᵥ W i w = y (w p) + graph p (f i) *ᵥ x w := by
      unfold W samplePt
      rw [mulVec_add, mulVec_mulVec, P.mul_inv, one_mulVec]
    rw [← mulVec_mulVec, hW, updateRow_mulVec, one_mulVec, dotProduct_add, graph_dot hi]
    by_cases h : b = p
    · simp [h]
    · simp [h, graph_free _ _ h, x]

end OAI.NumberTheory.Transcendence.MumfordTate.D
