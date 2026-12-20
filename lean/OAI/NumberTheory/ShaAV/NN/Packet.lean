module

public import OAI.NumberTheory.ShaAV.NN.Gap
public import OAI.NumberTheory.ShaAV.NN.Line

/-!
# Weighted jet packets

Given a distinguished variable of weight 1 (with all other variables of
weight `e`), we give a criterion to interpolate all jets through weighted
degree `n*e` in the space of degree `n + O(1)`.

Only two inputs besides an explicit lower bound on the slack:
* a recursion for the coordinate span;
* a lower bound on the dimension in a single degree upon restriction
  to the distinguished axis.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries Module

variable {σ K ι : Type*}

/-- Packet indices through weighted degree `r`. -/
abbrev Index (w : σ → ℕ) (r : ℕ) := {α : σ →₀ ℕ // Finsupp.weight w α ≤ r}

/-- Map extracting a packet. -/
def packet [CommRing K] (w : σ → ℕ) (r : ℕ) :
    MvPowerSeries σ K →ₗ[K] (Index w r → K) :=
  LinearMap.pi fun α => coeff α.val

private def key (z : σ) (α : σ →₀ ℕ) :=
  toLex ((α.erase z).degree, α z)

private theorem weight_split {z : σ} {e : ℕ} {w : σ → ℕ} (hz : w z = 1)
    (hw : ∀ i, i ≠ z → w i = e) (α : σ →₀ ℕ) :
    Finsupp.weight w α = (α.erase z).degree * e + α z := by
  conv_lhs => rw [← α.erase_add_single z]
  rw [map_add, Finsupp.weight_single, hz, smul_eq_mul, mul_one]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.degree_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  beta_reduce
  rw [smul_eq_mul, hw i]
  rintro rfl
  simp at hi

private theorem erase_eq {z : σ} {α β : σ →₀ ℕ} (hle : α.erase z ≤ β)
    (hk : key z β ≤ key z α) :
    β.erase z = α.erase z := by
  obtain ⟨γ, rfl⟩ := exists_add_of_le hle
  simp only [key, Finsupp.erase_add, Finsupp.erase_idem, map_add, Prod.Lex.toLex_le_toLex] at hk
  have h0 : γ.erase z = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  rw [Finsupp.erase_add, Finsupp.erase_idem, h0, add_zero]

variable [Finite σ] [Field K]

private theorem coeff_lead (z : σ) (α : σ →₀ ℕ) (f : MvPowerSeries σ K) :
    coeff α (monomial (α.erase z) 1 * f) = PowerSeries.coeff (α z) (axis z f) := by
  rw [coeff_axis, coeff_monomial_mul]
  have ha := α.erase_add_single z
  rw [if_pos, one_mul]
  · rw [tsub_eq_of_eq_add (α.single_add_erase z).symm]
  · exact le_self_add.trans ha.le

private theorem coeff_before {z : σ} {α β : σ →₀ ℕ} {f : MvPowerSeries σ K}
    (ho : PowerSeries.order (axis z f) = ↑(α z)) (hne : β ≠ α)
    (hk : key z β ≤ key z α) :
    coeff β (monomial (α.erase z) 1 * f) = 0 := by
  by_cases h : α.erase z ≤ β
  · have he := erase_eq h hk
    rw [← he, coeff_lead]
    apply (PowerSeries.order_eq_nat.mp ho).2
    have : β z ≤ α z := by simpa [key, he, Prod.Lex.toLex_le_toLex] using hk
    refine lt_of_le_of_ne this fun hz => hne ?_
    exact (β.erase_add_single z).symm.trans (by rw [he, hz, α.erase_add_single z])
  · rw [coeff_monomial_mul, if_neg h]

private theorem map_axes_axis (z : σ) :
    (axes σ K).map (axis z).toLinearMap = axes Unit K := by
  apply le_antisymm
  · rw [axes, map_space, space_le]
    rintro (_ | i)
    · change axis z 1 ∈ _
      rw [map_one]
      exact one_mem_axes
    · change line _ (X i) ∈ _
      rw [line_X]
      exact Submodule.smul_mem _ _ (X_mem_axes ())
  · apply axes_le
    · exact ⟨1, one_mem_axes, map_one (axis z)⟩
    · rintro ⟨⟩
      refine ⟨X z, X_mem_axes z, ?_⟩
      change line (axisDir z) (X z) = PowerSeries.X
      rw [line_X, axisDir, if_pos rfl, one_smul]

/-- Finite-degree certificate for simultaneous packet surjectivity
(uses identities of full formal series). -/
def Certified (δ : ι → MvPowerSeries σ K) (w : σ → ℕ) (e s : ℕ) : Prop :=
  0 < e ∧ ∃ c : ℕ, Rec (axes σ K) (space δ) c ∧
    Nat.card (Fin c → ι) * (c + 1) ≤ s ∧
    (IsEmpty σ ∨ ∃ (z : σ) (N : ℕ), w z = 1 ∧ (∀ i, i ≠ z → w i = e) ∧
      e * N + 1 < finrank K ↥(space (axis z ∘ δ) ^ N) + N)

namespace Certified

variable {δ : ι → MvPowerSeries σ K} {w : σ → ℕ} {e s : ℕ}

theorem finite_index (h : Certified δ w e s) (n : ℕ) : Finite (Index w n) := by
  have hw (i : σ) : w i ≠ 0 := by
    rcases h with ⟨he, c, _, _, h0 | ⟨z, _, hz, hw, _⟩⟩
    · exact isEmptyElim i
    · rcases eq_or_ne i z with rfl | hne
      · rw [hz]
        exact one_ne_zero
      · rw [hw i hne]
        exact he.ne'
  exact (Finsupp.finite_of_nat_weight_le w hw n).to_subtype

variable [Finite ι]

theorem packet_surjective (h : Certified δ w e s) (n : ℕ) :
    Function.Surjective ((packet w (n * e)).domRestrict (space δ ^ (n + s))) := by
  haveI := h.finite_index (n * e)
  rcases h with ⟨he, c, r, hs, hempty | ⟨z, N, hz, hw, hwit⟩⟩
  · apply surjective_of_triangular _ (fun _ => (0 : ℕ))
    rintro ⟨α, hα⟩
    have hone : 1 ∈ space δ ^ (n + s) := by
      simpa using (space δ).pow_mem_pow r.one_mem (n + s)
    refine ⟨⟨1, hone⟩, ?_, fun _ hne => (hne (Subsingleton.elim _ _)).elim⟩
    change coeff α (1 : MvPowerSeries σ K) ≠ 0
    rw [Subsingleton.elim α 0]
    simp
  apply surjective_of_triangular _ (fun α => key z α.val)
  rintro ⟨α, hα⟩
  rw [weight_split hz hw] at hα
  let t := (α.erase z).degree
  have ht : t ≤ n := Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans hα) he
  have hm : α z ≤ (n - t) * e := by
    rw [Nat.sub_mul]
    dsimp only [t]
    omega
  have hs' : finrank K ↥(space (axis z ∘ δ) ^ c) * (c + 1) ≤ s := by
    letI := Fintype.ofFinite (Fin c → ι)
    apply le_trans (Nat.mul_le_mul_right _ _) hs
    rw [space_pow_words, Nat.card_eq_fintype_card]
    exact finrank_range_le_card _

  obtain ⟨g, hg, ho⟩ := fill_gap (r.map (axis z) (map_axes_axis z)) hwit hs' hm
  rw [← map_space, ← Submodule.map_pow] at hg
  obtain ⟨f, hf, rfl⟩ := hg
  refine ⟨⟨monomial (α.erase z) 1 * f, ?_⟩, ?_, ?_⟩
  · rw [show n + s = t + (n - t + s) by omega, pow_add]
    exact Submodule.mul_mem_mul
      (pow_le_pow_left' r.le t (monomial_mem_axes_pow le_rfl _)) hf
  · change coeff α (monomial _ 1 * f) ≠ 0
    rw [coeff_lead]
    exact (PowerSeries.order_eq_nat.mp ho).1
  · rintro ⟨β, hβ⟩ hne hkey
    exact coeff_before (α := α) ho (fun heq => hne (Subtype.ext heq)) hkey

end Certified

end SAV.NN
