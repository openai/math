module

public import OAI.NumberTheory.Langlands.Ram.Contact

/-!
# Lower numbering filtration

We extend by inertia at **all** nonpositive indices, including at
−1. Thus we model only the filtration *of inertia*. On (−1,∞) this
is standard lower numbering.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

private theorem e_pos : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L

/-- Lower-numbering ramification group. -/
def lower (r : ℝ) : Subgroup Gal(L/K) where
  carrier := {σ | ((max r 0 + 1) / ramIndex K L : ℝ) ≤ contact σ}
  one_mem' := by simp
  mul_mem' hx hy := (le_min hx hy).trans (min_le_contact_mul ..)
  inv_mem' {x} hx := by simpa using hx

lemma mem_lower (σ : Gal(L/K)) (r : ℝ) :
    σ ∈ lower K L r ↔ ((max r 0 + 1) / ramIndex K L : ℝ) ≤ contact σ := by
  unfold lower
  rfl

instance (r : ℝ) : (lower K L r).Normal where
  conj_mem σ h τ := by rwa [mem_lower, contact_conj, ← mem_lower]

lemma lower_antitone : Antitone (lower K L) := by
  intro r s h σ hs
  rw [mem_lower] at hs ⊢
  exact (WithTop.coe_le_coe.mpr (div_le_div_of_nonneg_right
    (by gcongr) (e_pos K L).le)).trans hs

/-- Finite inertia group. -/
@[expose] def inertia : Subgroup Gal(L/K) := lower K L 0

instance : (inertia K L).Normal := by unfold inertia; infer_instance

lemma lower_zero : lower K L 0 = inertia K L := rfl

lemma lower_of_nonpos {r : ℝ} (h : r ≤ 0) : lower K L r = inertia K L := by
  ext σ
  rw [inertia, mem_lower, mem_lower, max_eq_right h, max_self]

lemma lower_le_inertia (r : ℝ) : lower K L r ≤ inertia K L := by
  rcases le_total r 0 with h | h
  · exact (lower_of_nonpos K L h).le
  · exact lower_antitone K L h

lemma mem_inertia_iff_contact (σ : Gal(L/K)) :
    σ ∈ inertia K L ↔ (1 / (ramIndex K L : ℝ) : ℝ) ≤ contact σ := by
  rw [inertia, mem_lower, max_self, zero_add]

lemma mem_inertia_iff (σ : Gal(L/K)) :
    σ ∈ inertia K L ↔ ∀ x : integers L, ‖σ x - x‖ < 1 := by
  simp only [mem_inertia_iff_contact, le_contact_iff, inv_ramIndex_le_depth]

lemma contact_pos_iff (σ : Gal(L/K)) :
    0 < contact σ ↔ σ ∈ inertia K L := by
  constructor
  · rw [mem_inertia_iff]
    intro h x
    exact (depth_pos K).mp (h.trans_le (contact_le_depth σ x))
  · rw [mem_inertia_iff_contact]
    exact lt_of_lt_of_le ((WithTop.coe_pos).mpr (one_div_pos.mpr (e_pos K L)))

lemma mem_lower_iff (σ : Gal(L/K)) {r : ℝ} (hr : -1 < r) :
    σ ∈ lower K L r ↔ ((r + 1) / ramIndex K L : ℝ) ≤ contact σ := by
  rcases le_total 0 r with h | h
  · rw [mem_lower, max_eq_left h]
  · rw [lower_of_nonpos K L h]
    constructor
    · rw [mem_inertia_iff_contact]
      exact le_trans (WithTop.coe_le_coe.mpr
        (div_le_div_of_nonneg_right (by linarith) (e_pos K L).le))
    · rw [← contact_pos_iff]
      exact lt_of_lt_of_le (WithTop.coe_pos.mpr (div_pos (by linarith) (e_pos K L)))

/-- Last lower index at which the element occurs (for a nonidentity
inertia element); −1 outside inertia and for the identity. -/
@[expose] def lowerEnd (σ : Gal(L/K)) : ℝ :=
  contactR σ * ramIndex K L - 1

lemma mem_lower_iff_end {σ : Gal(L/K)} (h : σ ≠ 1) (r : ℝ) :
    σ ∈ lower K L r ↔ σ ∈ inertia K L ∧ r ≤ lowerEnd K L σ := by
  rw [mem_lower, mem_inertia_iff_contact, ← coe_contactR h, WithTop.coe_le_coe,
    WithTop.coe_le_coe, div_le_iff₀ (e_pos K L), div_le_iff₀ (e_pos K L),
    ← le_sub_iff_add_le, max_le_iff, and_comm]
  simp only [lowerEnd, sub_nonneg]

lemma mem_lower_left {σ : Gal(L/K)} {r : ℝ}
    (h : ∀ s < r, σ ∈ lower K L s) :
    σ ∈ lower K L r := by
  obtain rfl | hσ := eq_or_ne σ 1
  · exact Subgroup.one_mem _
  simp_rw [mem_lower_iff_end K L hσ] at ⊢ h
  exact ⟨(h (r-1) (by linarith)).1, le_of_forall_lt_imp_le_of_dense
    (fun s hs ↦ (h s hs).2)⟩

lemma iInf_lower : ⨅ r, lower K L r = ⊥ := by
  refine le_bot_iff.mp fun σ hσ ↦ Subgroup.mem_bot.mpr ?_
  by_contra h
  have := (mem_lower_iff_end K L h _).mp (Subgroup.mem_iInf.mp hσ (lowerEnd K L σ + 1))
  linarith [this.2]

/-- Strict right limit in lower numbering. -/
@[expose] def lowerPlus (r : ℝ) : Subgroup Gal(L/K) :=
  ⨆ s : Set.Ioi r, lower K L s

instance (r : ℝ) : (lowerPlus K L r).Normal :=
  Subgroup.iSup_normal _

lemma lower_le_lowerPlus {r s : ℝ} (h : r < s) :
    lower K L s ≤ lowerPlus K L r :=
  le_iSup (fun s : Set.Ioi r => lower K L s) ⟨s, h⟩

lemma lowerPlus_le_lower (r : ℝ) : lowerPlus K L r ≤ lower K L r :=
  iSup_le fun s ↦ lower_antitone K L (le_of_lt s.prop)

lemma lowerPlus_antitone : Antitone (lowerPlus K L) := by
  intro r s hrs
  exact iSup_le fun t ↦ lower_le_lowerPlus K L (lt_of_le_of_lt hrs t.prop)

lemma mem_lowerPlus (σ : Gal(L/K)) (r : ℝ) :
    σ ∈ lowerPlus K L r ↔ ∃ s > r, σ ∈ lower K L s := by
  rw [lowerPlus, Subgroup.mem_iSup_of_directed]
  · simp
  · exact fun s t ↦ ⟨min s t, lower_antitone K L (min_le_left _ _),
      lower_antitone K L (min_le_right _ _)⟩

lemma mem_lowerPlus_iff_end {σ : Gal(L/K)} (h : σ ≠ 1) (r : ℝ) :
    σ ∈ lowerPlus K L r ↔ σ ∈ inertia K L ∧ r < lowerEnd K L σ := by
  rw [mem_lowerPlus]
  simp_rw [mem_lower_iff_end K L h]
  exact ⟨fun ⟨_, hrs, hσ, hs⟩ ↦ ⟨hσ, lt_of_lt_of_le hrs hs⟩,
    fun ⟨hσ, hr⟩ ↦ ⟨_, hr, hσ, le_rfl⟩⟩

lemma mem_lowerPlus_iff (σ : Gal(L/K)) {r : ℝ} (hr : -1 ≤ r) :
    σ ∈ lowerPlus K L r ↔ ((r + 1) / ramIndex K L : ℝ) < contact σ := by
  obtain rfl | h := eq_or_ne σ 1
  · simp
  have hiff : ((r + 1) / ramIndex K L : ℝ) < contact σ ↔ r < lowerEnd K L σ := by
    rw [← coe_contactR h, WithTop.coe_lt_coe, div_lt_iff₀ (e_pos K L), lowerEnd, lt_sub_iff_add_lt]
  rw [mem_lowerPlus_iff_end K L h, ← contact_pos_iff]
  exact ⟨fun h ↦ hiff.mpr h.2,
    fun h ↦ ⟨lt_of_le_of_lt (WithTop.coe_nonneg.mpr
      (div_nonneg (by linarith) (e_pos K L).le)) h, hiff.mp h⟩⟩

end OAI.NumberTheory.Langlands.Ram
