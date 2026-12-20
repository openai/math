module

public import OAI.NumberTheory.ShaAV.NN.Packet
import OAI.NumberTheory.ShaAV.Polar.Minor

/-!
# Spreading out packet certificates

The dimensions of finitely generated spaces of series can be preserved
under specialization to fields avoiding one denominator, by a finite
minor. We apply this to both inclusions in the recursion hypothesis, and to
the rank inequality witnessing growth along the axis.
-/

public section
noncomputable section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries Module

variable {σ R K ι : Type*} [CommRing R] [Field K]

universe u

private def minor (δ : ι → MvPowerSeries σ R) {n : ℕ}
    (c : Fin n → ι) (r : Fin n → σ →₀ ℕ) : R :=
  (Matrix.of fun i j => coeff (r i) (δ (c j))).det

private theorem independent_iff (δ : ι → MvPowerSeries σ R)
    (φ : R →+* K) {n : ℕ} (c : Fin n → ι) :
    LinearIndependent K ((map φ ∘ δ) ∘ c) ↔ ∃ r, φ (minor δ c r) ≠ 0 := by
  let f (j : Fin n) (a : σ →₀ ℕ) := coeff a (map φ (δ (c j)))
  change LinearIndependent K f ↔ _
  rw [Polar.eval_minor_test]
  apply exists_congr
  intro r
  rw [minor, RingHom.map_det]
  simp only [f, coeff_map]
  rfl

theorem map_words {S : Type*} [CommRing S] (φ : R →+* S)
    (δ : ι → MvPowerSeries σ R) (n : ℕ) :
    map φ ∘ words δ n = words (map φ ∘ δ) n :=
  funext fun _ => map_prod _ _ _

variable [Finite ι]

/-- Preserve a lower bound on rank away from one denominator. -/
theorem spread_lower (φ : R →+* K) (δ : ι → MvPowerSeries σ R) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      finrank K (space (map φ ∘ δ)) ≤ finrank L (space (map ψ ∘ δ)) := by
  obtain ⟨c, hc⟩ := Polar.select_independent
    (W := space (map φ ∘ δ)) rfl (Fintype.card_fin _).symm
  obtain ⟨r, hr⟩ := (independent_iff _ _ _).mp hc
  refine ⟨_, hr, fun L _ ψ h => ?_⟩
  have hi := (independent_iff δ ψ c).mpr ⟨r, h⟩
  apply le_trans ((finrank_span_eq_card hi).trans (Fintype.card_fin _)).ge
  exact Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- Rank can only drop upon specialization. -/
theorem specialized_le (φ : R →+* K) (hφ : Function.Injective φ)
    {L : Type*} [Field L] (ψ : R →+* L) (δ : ι → MvPowerSeries σ R) :
    finrank L (space (map ψ ∘ δ)) ≤ finrank K (space (map φ ∘ δ)) := by
  obtain ⟨d, hd, h⟩ := spread_lower ψ δ
  apply h K φ
  intro he
  have : d = 0 := hφ (he.trans (map_zero φ).symm)
  exact hd (by rw [this, map_zero])

/-- Preserve an inclusion away from one denominator. -/
theorem spread_le {κ : Type*} [Finite κ] (φ : R →+* K) (hφ : Function.Injective φ)
    (δ : ι → MvPowerSeries σ R) (ε : κ → MvPowerSeries σ R)
    (h : space (map φ ∘ δ) ≤ space (map φ ∘ ε)) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      space (map ψ ∘ δ) ≤ space (map ψ ∘ ε) := by
  obtain ⟨d, hd, hl⟩ := spread_lower φ ε
  refine ⟨d, hd, fun L _ ψ hψ => ?_⟩
  let η := Sum.elim δ ε
  have hφ' : space (map φ ∘ η) ≤ space (map φ ∘ ε) :=
    space_le.mpr (fun
      | .inl i => h (mem_space (map φ ∘ δ) i)
      | .inr i => mem_space (map φ ∘ ε) i)
  have he : space (map ψ ∘ ε) = space (map ψ ∘ η) :=
    Submodule.eq_of_le_of_finrank_le
      (space_le.mpr fun i => mem_space (map ψ ∘ η) (.inr i))
      (((specialized_le φ hφ ψ η).trans (Submodule.finrank_mono hφ')).trans (hl L ψ hψ))
  rw [he]
  exact space_le.mpr fun i => mem_space (map ψ ∘ η) (.inl i)

private theorem map_axial (φ : R →+* K) :
    map φ ∘ axial σ R = axial σ K :=
  funext (fun
    | none => map_one (map φ)
    | some i => map_X φ i)

private def step (δ : ι → MvPowerSeries σ R) (c : ℕ) :=
  fun p : Option σ × (Fin c → ι) => axial σ R p.1 * words δ c p.2

omit [Finite ι] in
private theorem map_step (φ : R →+* K) (δ : ι → MvPowerSeries σ R) (c : ℕ) :
    space (map φ ∘ step δ c) = axes σ K * space (map φ ∘ δ) ^ c := by
  rw [axes, space_pow_words, space_mul, ← map_axial φ, ← map_words]
  exact congrArg space (funext fun _ => map_mul (map φ) _ _)

variable [Finite σ]

theorem spread_rec (φ : R →+* K) (hφ : Function.Injective φ)
    (δ : ι → MvPowerSeries σ R) {c : ℕ} (r : Rec (axes σ K) (space (map φ ∘ δ)) c) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      Rec (axes σ L) (space (map ψ ∘ δ)) c := by
  obtain ⟨a, ha, ha'⟩ := spread_le φ hφ (axial σ R) δ (by rw [map_axial]; exact r.le)
  obtain ⟨b, hb, hb'⟩ := spread_le φ hφ (words δ (c + 1)) (step δ c)
    (by rw [map_words, ← space_pow_words, map_step]; exact r.step)
  refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero ha hb, fun L _ ψ h => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at h
  refine ⟨one_mem_axes, ?_, inferInstance, ?_⟩
  · rw [axes, ← map_axial ψ]
    exact ha' L ψ h.1
  · rw [← map_step, space_pow_words, ← map_words]
    exact hb' L ψ h.2

omit [Finite ι] in
private theorem map_axis (φ : R →+* K) (δ : ι → MvPowerSeries σ R) (z : σ) :
    map φ ∘ (axis z ∘ δ) = axis z ∘ (map φ ∘ δ) := by
  funext i
  apply PowerSeries.ext
  intro n
  simp only [Function.comp_apply, coeff_axis, coeff_map]
  rw [← coeff_axis z n (δ i)]
  exact PowerSeries.coeff_map _ _ _

/-- Preserve the whole certificate. -/
theorem spread_certified (φ : R →+* K) (hφ : Function.Injective φ)
    (δ : ι → MvPowerSeries σ R) {w : σ → ℕ} {e s : ℕ}
    (h : Certified (map φ ∘ δ) w e s) :
    ∃ d : R, φ d ≠ 0 ∧ ∀ (L : Type u) [Field L] (ψ : R →+* L), ψ d ≠ 0 →
      Certified (map ψ ∘ δ) w e s := by
  obtain ⟨he, c, r, hs, hw⟩ := h
  obtain ⟨a, ha, ha'⟩ := spread_rec φ hφ δ r
  rcases hw with hempty | ⟨z, N, hz, hwt, hw⟩
  · exact ⟨a, ha, fun L _ ψ hψ => ⟨he, c, ha' L ψ hψ, hs, .inl hempty⟩⟩
  obtain ⟨b, hb, hb'⟩ := spread_lower φ (words (axis z ∘ δ) N)
  refine ⟨a * b, by rw [map_mul]; exact mul_ne_zero ha hb, fun L _ ψ hψ => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hψ
  refine ⟨he, c, ha' L ψ hψ.1, hs, .inr ⟨z, N, hz, hwt, ?_⟩⟩
  refine hw.trans_le (Nat.add_le_add_right ?_ N)
  rw [space_pow_words, space_pow_words, ← map_axis, ← map_axis, ← map_words, ← map_words]
  exact hb' L ψ hψ.2

end SAV.NN
