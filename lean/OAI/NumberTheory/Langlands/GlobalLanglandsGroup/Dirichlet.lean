module

public import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Dirichlet covering trick (for inv:lower)

Let `r` map a compact neighborhood K of an additive group A onto T. Suppose K is covered
by N translates of d K (d a dilation homomorphism). Then T is covered by the images of K-K
under `f k = (r ∘ d^[i]) / k`, for integers k between 1 and N^i. Moreover its Haar probability
is dominated by pushforwards of a fixed finite measure supported on a slightly larger
compact. This coarser variant of `inv:cover` will suffice and avoids volume bookkeeping.
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology
open scoped Pointwise ENNReal

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dirichlet

variable {A T : Type} [AddCommGroup A] [AddCommGroup T]
    {K : Set A} {d : A →+ A} {N : ℕ}

/-- K can be covered by at most N translates of d K. -/
def Cover (K : Set A) (d : A →+ A) (N : ℕ) : Prop :=
  ∃ S : Finset A, S.card ≤ N ∧ K ⊆ (S : Set A) + d '' K

lemma exists_cover [TopologicalSpace A] [IsTopologicalAddGroup A]
    (hK : IsCompact K) (hd : d '' K ∈ 𝓝 (0 : A)) :
    ∃ N ≥ 2, Cover K d N := by
  obtain ⟨S, -, h⟩ := hK.elim_nhds_subcover
    (fun y ↦ (· - y) ⁻¹' (d '' K)) fun y _ ↦
      (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds (by simpa)
  refine ⟨max 2 S.card, le_max_left .., S, le_max_right .., ?_⟩
  intro x hx
  obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (h hx)
  exact ⟨y, hy, x-y, hyx, add_sub_cancel y x⟩

lemma Cover.iterate (h : Cover K d N) (i : ℕ) :
    ∃ S : Finset A, S.card ≤ N^i ∧ K ⊆ (S : Set A) + d^[i] '' K := by
  classical
  induction i with
  | zero => exact ⟨{0}, by simp, by simp⟩
  | succ i ih =>
    obtain ⟨S, hS, hc⟩ := h
    obtain ⟨T, hT, hc'⟩ := ih
    refine ⟨S + T.image d, Finset.card_add_le.trans ?_, ?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul hS (Finset.card_image_le.trans hT)
    rw [Finset.coe_add, Finset.coe_image]
    intro x hx
    obtain ⟨s, hs, _, ⟨y, hy, rfl⟩, rfl⟩ := hc hx
    obtain ⟨t, ht, _, ⟨z, hz, rfl⟩, rfl⟩ := hc' hy
    exact ⟨s + d t, ⟨s, hs, _, ⟨t, ht, rfl⟩, rfl⟩, _, ⟨z, hz, rfl⟩,
      by beta_reduce; rw [map_add, add_assoc, Function.iterate_succ_apply']⟩

lemma Cover.exists (h : Cover K d N) (i : ℕ) (r : A →+ T)
    (hr : ∀ t, ∃ z ∈ K, r z = t)
    (hinj : ∀ k : ℕ, 0 < k → Function.Injective (fun t : T ↦ k • t))
    (f : ℕ → A →+ T) (hf : ∀ k ∈ Finset.Icc 1 (N^i), ∀ z, k • f k z = r (d^[i] z))
    (t : T) :
    ∃ k ∈ Finset.Icc 1 (N^i), t ∈ f k '' (K-K) := by
  obtain ⟨S, hS, hc⟩ := h.iterate i
  have haux (n : Fin (N^i + 1)) : ∃ s : S, ∃ z ∈ K, r s + r (d^[i] z) = n.val • t := by
    obtain ⟨x, hx, he⟩ := hr (n.val • t)
    obtain ⟨s, hs, _, ⟨z, hz, rfl⟩, rfl⟩ := hc hx
    exact ⟨⟨s, hs⟩, z, hz, (map_add _ _ _).symm.trans he⟩
  choose s z hz hsz using haux
  obtain ⟨m, n, hmn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simpa)
  wlog hm : n < m generalizing m n
  · exact this n m hmn.symm he.symm (by omega)
  have hk : m.val - n.val ∈ Finset.Icc 1 (N^i) := Finset.mem_Icc.mpr (by omega)
  refine ⟨_, hk, z m - z n, Set.sub_mem_sub (hz m) (hz n), ?_⟩
  apply hinj _ (Finset.mem_Icc.mp hk).1
  beta_reduce
  rw [map_sub, smul_sub, hf _ hk, hf _ hk, sub_nsmul _ (show n.val ≤ m.val from hm.le),
    ← sub_eq_add_neg, ← hsz, ← hsz, he,
    add_sub_add_left_eq_sub]

lemma compact_sub [TopologicalSpace A] [IsTopologicalAddGroup A] {L : Set A}
    (hK : IsCompact K) (hL : IsCompact L) : IsCompact (K - L) := by
  change IsCompact (Set.image2 (· - ·) K L)
  rw [← Set.image_prod]
  exact (hK.prod hL).image continuous_sub

variable [TopologicalSpace A] [IsTopologicalAddGroup A] [T2Space A]
  [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace T] [IsTopologicalAddGroup T] [T2Space T]
  [MeasurableSpace T] [BorelSpace T] [SecondCountableTopology T]
  (μ : Measure A) [μ.IsAddLeftInvariant] [SFinite μ]
  (ν : Measure T) [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν]

lemma mul_lintegral_preimage_le (hK : IsCompact K)
    (f : A →+ T) (hf : Continuous f) (g : T → ℝ≥0∞) (hg : Measurable g) :
    μ K * (∫⁻ t, (f '' (K-K)).indicator g t ∂ν)
      ≤ ∫⁻ z in K-K-K+K, g (f z) ∂μ := by
  let U := f '' (K-K)
  have hU : MeasurableSet U := ((compact_sub hK hK).image hf).measurableSet
  calc
    _ = ∫⁻ z in K, ∫⁻ t, U.indicator g (f z + t) ∂ν ∂μ := by
      simp_rw [lintegral_add_left_eq_self, setLIntegral_const, mul_comm _ (μ K)]
      rfl
    _ = ∫⁻ t, ∫⁻ z in K, U.indicator g (f z + t) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      exact ((hg.indicator hU).comp ((hf.measurable.comp measurable_fst).add measurable_snd)
        ).aemeasurable
    _ ≤ ∫⁻ _t : T, ∫⁻ z in K-K-K+K, g (f z) ∂μ ∂ν := by
      refine lintegral_mono fun t ↦ ?_
      rw [← lintegral_indicator hK.measurableSet,
        ← lintegral_indicator ((compact_sub (compact_sub hK hK) hK).add hK).measurableSet]
      by_cases h : ∃ z ∈ K, f z + t ∈ U
      · obtain ⟨z, hz, y, hy, he⟩ := h
        conv_rhs => rw [← lintegral_add_left_eq_self _ (y-z)]
        refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ K
        · rw [Set.indicator_of_mem hw,
            Set.indicator_of_mem (Set.add_mem_add (Set.sub_mem_sub hy hz) hw),
            map_add, map_sub, he, add_sub_cancel_left, add_comm t]
          exact Set.indicator_le_self _ _ _
        · rw [Set.indicator_of_notMem hw]; exact zero_le
      · refine lintegral_mono fun w ↦ ?_
        by_cases hw : w ∈ K
        · rw [Set.indicator_of_mem hw, Set.indicator_of_notMem (fun he ↦ h ⟨w, hw, he⟩)]
          exact zero_le
        · rw [Set.indicator_of_notMem hw]; exact zero_le
    _ = _ := by simp

/-- Compare probability to a sum of pushforwards using Dirichlet covering. -/
lemma Cover.mul_lintegral_le (h : Cover K d N) (hK : IsCompact K) (i : ℕ) (r : A →+ T)
    (hr : ∀ t, ∃ z ∈ K, r z = t)
    (hinj : ∀ k : ℕ, 0 < k → Function.Injective (fun t : T ↦ k • t))
    (f : ℕ → A →+ T) (hc : ∀ k ∈ Finset.Icc 1 (N^i), Continuous (f k))
    (hf : ∀ k ∈ Finset.Icc 1 (N^i), ∀ z, k • f k z = r (d^[i] z))
    (g : T → ℝ≥0∞) (hg : Measurable g) :
    μ K * (∫⁻ t, g t ∂ν)
      ≤ ∑ k ∈ Finset.Icc 1 (N^i), ∫⁻ z in K-K-K+K, g (f k z) ∂μ := by
  calc
    _ ≤ μ K * (∫⁻ t, ∑ k ∈ Finset.Icc 1 (N^i), (f k '' (K-K)).indicator g t ∂ν) := by
      refine mul_le_mul_right (lintegral_mono fun t ↦ ?_) _
      obtain ⟨k, hk, hkt⟩ := h.exists i r hr hinj f hf t
      exact le_trans (Set.indicator_of_mem hkt g).ge (Finset.single_le_sum
        (f := fun k ↦ (f k '' (K-K)).indicator g t) (fun _ _ ↦ zero_le) hk)
    _ ≤ _ := by
      rw [lintegral_finsetSum, Finset.mul_sum]
      · exact Finset.sum_le_sum fun k hk ↦ mul_lintegral_preimage_le μ ν hK _ (hc k hk) g hg
      · exact fun k hk ↦ hg.indicator ((compact_sub hK hK).image (hc k hk)).measurableSet

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dirichlet
