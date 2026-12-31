module

public import OAI.NumberTheory.Langlands.Ram.Herbrand
public import OAI.NumberTheory.Langlands.Ram.Lower

/-!
# Finite upper numbering filtration

For finite Galois extensions. (Definitions make sense in general,
but are not designed as an automorphism filtration in the nonnormal
case.) As in `Lower`, the filtration is extended by inertia for *all*
nonpositive indices.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

/-- Upper-numbering ramification group, left-continuous. -/
@[expose] def upper (r : ℝ) : Subgroup Gal(L/K) :=
  lower K L (psi K L r)

/-- Strict right limit upper-numbering group. -/
@[expose] def upperPlus (r : ℝ) : Subgroup Gal(L/K) :=
  lowerPlus K L (psi K L r)

/-- Wild inertia. -/
@[expose] def wild : Subgroup Gal(L/K) := upperPlus K L 0

/-- Last upper index at which the element occurs (for a nonidentity
inertia element); −1 outside inertia and for the identity. -/
@[expose] def upperEnd (σ : Gal(L/K)) : ℝ := phi K L (lowerEnd K L σ)

instance (r : ℝ) : (upper K L r).Normal := by unfold upper; infer_instance
instance (r : ℝ) : (upperPlus K L r).Normal := by unfold upperPlus; infer_instance
instance : (wild K L).Normal := by unfold wild; infer_instance

@[simp] lemma upper_phi (t : ℝ) : upper K L (phi K L t) = lower K L t := by
  rw [upper, psi_phi]

@[simp] lemma upperPlus_phi (t : ℝ) : upperPlus K L (phi K L t) = lowerPlus K L t := by
  rw [upperPlus, psi_phi]

lemma upper_of_nonpos {r : ℝ} (hr : r ≤ 0) : upper K L r = inertia K L := by
  rw [upper, psi_of_nonpos K L hr, lower_of_nonpos K L hr]

@[simp] lemma upper_zero : upper K L 0 = inertia K L := upper_of_nonpos K L le_rfl

lemma upper_le_inertia (r : ℝ) : upper K L r ≤ inertia K L :=
  lower_le_inertia K L _

lemma upper_antitone : Antitone (upper K L) :=
  (lower_antitone K L).comp_monotone (psi K L).monotone

lemma upperPlus_le_upper (r : ℝ) : upperPlus K L r ≤ upper K L r :=
  lowerPlus_le_lower K L _

lemma upper_le_upperPlus {r s : ℝ} (h : r < s) :
    upper K L s ≤ upperPlus K L r :=
  lower_le_lowerPlus K L ((psi K L).strictMono h)

lemma upperPlus_antitone : Antitone (upperPlus K L) :=
  (lowerPlus_antitone K L).comp_monotone (psi K L).monotone

lemma upperPlus_of_neg {r : ℝ} (hr : r < 0) : upperPlus K L r = inertia K L :=
  le_antisymm ((upperPlus_le_upper K L r).trans (upper_le_inertia ..))
    (upper_zero K L ▸ upper_le_upperPlus K L hr)

lemma mem_upper_iff_end {σ : Gal(L/K)} (h : σ ≠ 1) (r : ℝ) :
    σ ∈ upper K L r ↔ σ ∈ inertia K L ∧ r ≤ upperEnd K L σ := by
  rw [upper, mem_lower_iff_end K L h, upperEnd]
  simp only [← (psi K L).le_iff_le (x := r), psi_phi]

lemma mem_upperPlus_iff_end {σ : Gal(L/K)} (h : σ ≠ 1) (r : ℝ) :
    σ ∈ upperPlus K L r ↔ σ ∈ inertia K L ∧ r < upperEnd K L σ := by
  rw [upperPlus, mem_lowerPlus_iff_end K L h, upperEnd]
  simp only [← (psi K L).lt_iff_lt (x := r), psi_phi]

lemma mem_upper_left {σ : Gal(L/K)} {r : ℝ}
    (h : ∀ s < r, σ ∈ upper K L s) : σ ∈ upper K L r := by
  apply mem_lower_left
  intro t ht
  rw [← upper_phi]
  exact h _ (by rwa [← (psi K L).lt_iff_lt, psi_phi])

lemma mem_upperPlus (σ : Gal(L/K)) (r : ℝ) :
    σ ∈ upperPlus K L r ↔ ∃ s > r, σ ∈ upper K L s := by
  constructor
  · rw [upperPlus, mem_lowerPlus]
    rintro ⟨t, ht, ht'⟩
    exact ⟨phi K L t, (psi K L).lt_iff_lt.mp (by rwa [psi_phi]),
      by rwa [upper_phi]⟩
  · exact fun ⟨_, hs, hs'⟩ ↦ upper_le_upperPlus K L hs hs'

lemma iInf_upper : ⨅ r, upper K L r = ⊥ := by
  rw [← iInf_lower K L]
  exact (psi K L).surjective.iInf_comp _

lemma mem_upper_cost (σ : Gal(L/K)) {c : ℝ} (hc : 0 < c) :
    σ ∈ upper K L (c - 1) ↔ (height K L c : WithTop ℝ) ≤ contact σ := by
  apply mem_lower_iff
  rw [← (phi K L).lt_iff_lt, phi_psi, phi_of_nonpos K L (by norm_num : (-1 : ℝ) ≤ 0)]
  linarith

lemma mem_upperPlus_cost (σ : Gal(L/K)) {c : ℝ} (hc : 0 ≤ c) :
    σ ∈ upperPlus K L (c - 1) ↔ (height K L c : WithTop ℝ) < contact σ := by
  apply mem_lowerPlus_iff
  rw [← (phi K L).le_iff_le, phi_psi, phi_of_nonpos K L (by norm_num : (-1 : ℝ) ≤ 0)]
  linarith

end OAI.NumberTheory.Langlands.Ram
