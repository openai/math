module

public import OAI.NumberTheory.ShaAV.Analytic.Basic

/-!
# Limits in a fixed absolute value
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open Filter Topology
variable {α β : Type*} (w : World)

/-- The normed-field model of the world. -/
def NormedModel : World → Type
  | .inf _ => ℂ
  | @fin p _ => Cp p

instance : NormedField w.NormedModel := match w with
  | .inf _ => inferInstanceAs (NormedField ℂ)
  | @fin p _ => inferInstanceAs (NormedField (Cp p))

instance : CompleteSpace w.NormedModel := match w with
  | .inf _ => inferInstanceAs (CompleteSpace ℂ)
  | @fin p _ => inferInstanceAs (CompleteSpace (Cp p))

/-- Transfer to the normed-field model. -/
def loc : ℂ ≃+* w.NormedModel := match w with
  | .inf g => g
  | .fin e => e

@[simp] lemma norm_loc (a : ℂ) : ‖w.loc a‖ = w.v a := by cases w <;> rfl

@[simp] lemma dist_loc (a b : ℂ) : dist (w.loc a) (w.loc b) = w.v (a - b) := by
  rw [dist_eq_norm, ← map_sub, norm_loc]

/-- Convergence of a filter of complex numbers in the chosen absolute value. -/
def Limit (l : Filter α) (f : α → ℂ) (a : ℂ) : Prop :=
  Tendsto (fun i => w.loc (f i)) l (𝓝 (w.loc a))

variable {w} {l : Filter α} {f g : α → ℂ} {a b : ℂ}

lemma limit_iff_lt :
    w.Limit l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) < ε := by
  simp only [Limit, Metric.tendsto_nhds, dist_loc]

lemma limit_iff :
    w.Limit l f a ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, w.v (f i - a) ≤ ε := by
  rw [limit_iff_lt]
  constructor
  · exact fun h ε he => (h ε he).mono fun _ hi => hi.le
  · exact fun h _ he => (h _ (half_pos he)).mono fun _ hi => hi.trans_lt (half_lt_self he)

lemma Limit.tendsto (hf : w.Limit l f a) :
    Tendsto (fun i => w.loc (f i)) l (𝓝 (w.loc a)) := hf

lemma Limit.unique [l.NeBot] (ha : w.Limit l f a) (hb : w.Limit l f b) :
    a = b :=
  w.loc.injective (tendsto_nhds_unique ha hb)

lemma Limit.norm (hf : w.Limit l f a) :
    Tendsto (fun i => w.v (f i)) l (𝓝 (w.v a)) := by
  simpa using hf.tendsto.norm

lemma limit_const : w.Limit l (fun _ => a) a :=
  tendsto_const_nhds

lemma Limit.congr (hf : w.Limit l f a) (h : f =ᶠ[l] g) : w.Limit l g a :=
  hf.tendsto.congr' (h.mono fun _ => congrArg _)

lemma Limit.comp (hf : w.Limit l f a) {l' : Filter β} {u : β → α}
    (h : Tendsto u l' l) : w.Limit l' (fun i => f (u i)) a :=
  hf.tendsto.comp h

lemma Limit.add (hf : w.Limit l f a) (hg : w.Limit l g b) :
    w.Limit l (fun i => f i + g i) (a + b) := by
  simpa only [Limit, map_add] using hf.tendsto.add hg.tendsto

lemma Limit.sub (hf : w.Limit l f a) (hg : w.Limit l g b) :
    w.Limit l (fun i => f i - g i) (a - b) := by
  simpa only [Limit, map_sub] using hf.tendsto.sub hg.tendsto

lemma Limit.mul (hf : w.Limit l f a) (hg : w.Limit l g b) :
    w.Limit l (fun i => f i * g i) (a * b) := by
  simpa only [Limit, map_mul] using hf.tendsto.mul hg.tendsto

lemma Limit.pow (hf : w.Limit l f a) (n : ℕ) :
    w.Limit l (fun i => f i ^ n) (a ^ n) := by
  simpa only [Limit, map_pow] using hf.tendsto.pow n

lemma Limit.inv (hf : w.Limit l f a) (ha : a ≠ 0) :
    w.Limit l (fun i => (f i)⁻¹) a⁻¹ := by
  simpa only [Limit, map_inv₀] using hf.tendsto.inv₀ (by simpa using ha)

lemma limit_sum {u : β → α → ℂ} {v : β → ℂ}
    (s : Finset β) (h : ∀ j ∈ s, w.Limit l (u j) (v j)) :
    w.Limit l (fun i => ∑ j ∈ s, u j i) (∑ j ∈ s, v j) := by
  simp only [Limit, map_sum]
  exact tendsto_finsetSum s h

lemma limit_prod {u : β → α → ℂ} {v : β → ℂ}
    (s : Finset β) (h : ∀ j ∈ s, w.Limit l (u j) (v j)) :
    w.Limit l (fun i => ∏ j ∈ s, u j i) (∏ j ∈ s, v j) := by
  simp only [Limit, map_prod]
  exact tendsto_finsetProd s h

lemma exists_limit [l.NeBot]
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ i ∈ s, ∀ j ∈ s, w.v (f i - f j) ≤ ε) :
    ∃ a, w.Limit l f a := by
  have : Cauchy (l.map fun i => w.loc (f i)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨s, hs, h⟩ := h _ (half_pos he)
    refine ⟨_, image_mem_map hs, ?_⟩
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [dist_loc]
    exact (h i hi j hj).trans_lt (half_lt_self he)
  obtain ⟨b, hb⟩ := CompleteSpace.complete this
  obtain ⟨a, rfl⟩ := w.loc.surjective b
  exact ⟨a, hb⟩

lemma hasSum_iff :
    w.HasSum f a ↔ w.Limit atTop (fun s : Finset α => ∑ i ∈ s, f i) a := by
  simp only [HasSum, limit_iff, eventually_atTop]

lemma hasSum_iff_loc :
    w.HasSum f a ↔ _root_.HasSum (fun i => w.loc (f i)) (w.loc a) := by
  simp only [hasSum_iff, Limit, map_sum]
  rfl

lemma HasSum.limit (h : w.HasSum f a) :
    w.Limit atTop (fun s : Finset α => ∑ i ∈ s, f i) a :=
  hasSum_iff.mp h

lemma HasSum.term_bound (h : w.HasSum f a) : ∃ B, ∀ i, w.v (f i) ≤ B := by
  obtain ⟨B, hB⟩ :=
    (hasSum_iff_loc.mp h).summable.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
  exact ⟨B, fun i => by simpa using hB (Set.mem_range_self i)⟩

lemma exists_hasSum {M : α → ℝ} (hM : Summable M) (h : ∀ i, w.v (f i) ≤ M i) :
    ∃ a, w.HasSum f a := by
  obtain ⟨b, hb⟩ : Summable (fun i => w.loc (f i)) :=
    hM.of_norm_bounded fun i => by simpa using h i
  obtain ⟨a, rfl⟩ := w.loc.surjective b
  exact ⟨a, hasSum_iff_loc.mpr hb⟩

lemma triangle_sum (w : World) (s : Finset α) (u : α → ℂ) :
    w.v (∑ i ∈ s, u i) ≤ ∑ i ∈ s, w.v (u i) := by
  simpa only [← map_sum, norm_loc] using norm_sum_le s (fun i => w.loc (u i))

end OAI.NumberTheory.RankCircuits.EC.World
