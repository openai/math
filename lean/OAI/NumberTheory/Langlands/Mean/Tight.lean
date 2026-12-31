module

public import OAI.NumberTheory.Langlands.Mean.Mass
import Mathlib.Tactic.Linarith

/-!
Tightness of a mean: arbitrarily large mass on a compact set.
We also use `Atomic`: arbitrarily large mass on a finite set.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Mean

open Set Filter Topology

variable {α β : Type*}

/-- Arbitrarily large mass on a finite set. -/
@[expose] def Atomic (μ : Mean α) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Set α, s.Finite ∧ 1 - ε < μ.mass s

section

variable {μ : Mean α}

lemma atomic_of_ae {s : Set α} (hs : s.Finite) (h : s ∈ μ.ae) : μ.Atomic :=
  fun _ he ↦ ⟨s, hs, (sub_lt_self _ he).trans_eq (μ.mem_ae.mp h).symm⟩

lemma atomic_dirac (a : α) : (dirac a).Atomic :=
  atomic_of_ae (finite_singleton a) (by rw [ae_dirac]; exact rfl)

lemma atomic_finset (s : Finset α) (p : α → ℝ) (hp hs) : (finset s p hp hs).Atomic :=
  atomic_of_ae (s.finite_toSet) (ae_finset ..)

/-- Estimate mass after binding. -/
lemma lt_mass_bind {k : α → Mean β} {s : Set α} {t : Set β} {ε : ℝ} (he : 0 ≤ ε)
    (hs : 1 - ε / 2 < μ.mass s) (ht : ∀ x ∈ s, 1 - ε / 2 ≤ (k x).mass t) :
    1 - ε < (μ.bind k).mass t := by
  -- off t: conditional mass ≤ ε/2 on s, ≤1 outside.
  have h : ∀ x ∈ s, (k x).mass tᶜ ≤ ε / 2 := by
    intro x hx
    rw [mass_compl]
    exact sub_le_comm.mpr (ht x hx)
  have h' := μ.le_mass (hasBound_mass k tᶜ) h (fun _ _ ↦ mass_le_one ..)
  rw [← mass_bind, mass_compl, one_mul] at h'
  have h'' : ε / 2 * μ.mass s ≤ ε / 2 :=
    mul_le_of_le_one_right (by positivity) (μ.mass_le_one _)
  linarith

variable [TopologicalSpace α]

lemma tight_of_ae {K : Set α} (hK : IsCompact K) (h : K ∈ μ.ae) : μ.Tight :=
  fun _ he ↦ ⟨K, hK, (sub_lt_self _ he).trans_eq (μ.mem_ae.mp h).symm⟩

lemma tight_of_compactSpace [CompactSpace α] (μ : Mean α) : μ.Tight :=
  tight_of_ae isCompact_univ univ_mem

lemma Atomic.tight (h : μ.Atomic) : μ.Tight := by
  intro ε he
  obtain ⟨s, hs, hs'⟩ := h ε he
  exact ⟨s, hs.isCompact, hs'⟩

lemma tight_dirac (a : α) : (dirac a).Tight := (atomic_dirac a).tight

lemma Tight.map [TopologicalSpace β] {f : α → β} (h : μ.Tight) (hf : Continuous f) :
    (μ.map f).Tight := by
  intro ε he
  obtain ⟨K, hK, hK'⟩ := h ε he
  refine ⟨_, hK.image hf, ?_⟩
  rw [mass_map]
  exact hK'.trans_le (μ.mass_mono (subset_preimage_image _ _))

/-- Tight if the pushforward along a proper map is tight. -/
lemma tight_of_map [TopologicalSpace β] {f : α → β}
    (hf : ∀ K, IsCompact K → IsCompact (f ⁻¹' K)) (h : (μ.map f).Tight) : μ.Tight := by
  intro ε he
  obtain ⟨K, hK, hK'⟩ := h ε he
  rw [mass_map] at hK'
  exact ⟨_, hf K hK, hK'⟩

lemma Tight.bind [TopologicalSpace β] {k : α → Mean β} (h : μ.Tight)
    (hk : ∀ K : Set α, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ L, IsCompact L ∧ ∀ x ∈ K, 1 - ε ≤ (k x).mass L) :
    (μ.bind k).Tight := by
  intro ε he
  obtain ⟨K, hK, hK'⟩ := h _ (half_pos he)
  obtain ⟨L, hL, hL'⟩ := hk K hK _ (half_pos he)
  exact ⟨L, hL, lt_mass_bind he.le hK' hL'⟩

lemma tight_bind_of_atomic {ν : Mean β} {k : β → Mean α} (h : ν.Atomic)
    (hk : ∀ x, (k x).Tight) : (ν.bind k).Tight := by
  intro ε he
  obtain ⟨s, hs, hs'⟩ := h _ (half_pos he)
  choose K hK hK' using fun x ↦ hk x _ (half_pos he)
  refine ⟨⋃ x ∈ s, K x, hs.isCompact_biUnion (fun x _ ↦ hK x), lt_mass_bind he.le hs' ?_⟩
  exact fun x hx ↦ (hK' x).le.trans ((k x).mass_mono (subset_biUnion_of_mem hx))

lemma Tight.mix {ν : Mean α} (h : μ.Tight) (h' : ν.Tight) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (μ.mix ν ht).Tight := by
  intro ε he
  obtain ⟨K, hK, hK'⟩ := h _ (half_pos he)
  obtain ⟨L, hL, hL'⟩ := h' _ (half_pos he)
  refine ⟨_, hK.union hL, ?_⟩
  rw [mass_mix]
  calc
    1 - ε < 1 - ε/2 := sub_lt_sub_left (half_lt_self he) _
    _ = (1 - t) * (1 - ε/2) + t * (1 - ε/2) := by rw [← add_mul, sub_add_cancel, one_mul]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (hK'.le.trans (μ.mass_mono subset_union_left))
        (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (hL'.le.trans (ν.mass_mono subset_union_right)) ht.1)

end

end OAI.NumberTheory.Langlands.Mean
