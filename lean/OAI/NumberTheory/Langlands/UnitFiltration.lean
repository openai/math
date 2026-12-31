module

public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Unit filtration on a nonarchimedean local field
-/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Unit filtration: level zero is the full group of integral units. -/
def unitFiltration (n : ℕ) : Subgroup Kˣ where
  carrier := {x | ‖(x : K)‖ = 1 ∧ (n : WithTop ℤ) ≤ ord K ((x : K) - 1)}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨by simp [hx, hy], ?_⟩
    rw [Units.val_mul, show (x : K) * y - 1 = x * ((y : K) - 1) + ((x : K) - 1) from by ring]
    apply le_trans (le_min _ hx') ((ord K).map_add _ _)
    rwa [AddValuation.map_mul, ord_eq_zero.mpr hx, zero_add]
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    have hi : ‖((x⁻¹ : Kˣ) : K)‖ = 1 := by simp [hx]
    refine ⟨hi, ?_⟩
    rw [show ((x⁻¹ : Kˣ) : K) - 1 = -(((x⁻¹ : Kˣ) : K) * ((x : K) - 1)) from by simp [mul_sub],
      AddValuation.map_neg, AddValuation.map_mul, ord_eq_zero.mpr hi, zero_add]
    exact hx'

theorem unitFiltration_antitone : Antitone (unitFiltration K) :=
  fun _ _ h _ hx ↦ ⟨hx.1, le_trans (by exact_mod_cast h) hx.2⟩

variable {K} {n : ℕ} {x : Kˣ}

theorem mem_unitFiltration :
    x ∈ unitFiltration K n ↔ ‖(x : K)‖ = 1 ∧ (n : WithTop ℤ) ≤ ord K ((x : K) - 1) := Iff.rfl

theorem mem_unitFiltration_zero :
    x ∈ unitFiltration K 0 ↔ ‖(x : K)‖ = 1 := by
  rw [mem_unitFiltration, Nat.cast_zero]
  exact and_iff_left_of_imp (fun h ↦ le_trans (by simp [ord_eq_zero.mpr h])
    ((ord K).map_sub _ _))

theorem mem_unitFiltration_of_pos (hn : 0 < n) :
    x ∈ unitFiltration K n ↔ (n : WithTop ℤ) ≤ ord K ((x : K) - 1) := by
  rw [mem_unitFiltration]
  refine and_iff_right_of_imp fun h ↦ ord_eq_zero.mp ?_
  have h' : ord K 1 < ord K ((x : K) - 1) := by
    rw [AddValuation.map_one]
    exact lt_of_lt_of_le (by exact_mod_cast hn) h
  simpa using (ord K).map_add_eq_of_lt_left h'

private theorem ball :
    (x : K) ∈ Metric.closedBall 1 (‖(uniformizer K : K)‖^n) ↔
      (n : WithTop ℤ) ≤ ord K ((x : K) - 1) := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← ordRadius_natCast, ← ordRadius_ord ((x : K) - 1)]
  exact (ordRadius_strictAnti K).le_iff_ge

variable (K)

theorem nhds_basis_unitFiltration :
    (𝓝 (1 : Kˣ)).HasBasis (fun _ ↦ True) (fun n ↦ (unitFiltration K n : Set Kˣ)) := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap, Units.val_one]
  apply (Metric.nhds_basis_closedBall.comap Units.val).to_hasBasis
  · intro r hr
    obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one hr (norm_uniformizer_lt_one K)
    exact ⟨n, trivial, fun x hx ↦ Metric.closedBall_subset_closedBall h.le (ball.mpr hx.2)⟩
  · intro n _
    exact ⟨‖(uniformizer K : K)‖ ^ (n+1), pow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _,
      fun _ hx ↦ unitFiltration_antitone K (Nat.le_succ _) ((mem_unitFiltration_of_pos
        (Nat.succ_pos _)).mpr (ball.mp hx))⟩

theorem unitFiltration_mem_nhds (n : ℕ) : (unitFiltration K n : Set Kˣ) ∈ 𝓝 (1 : Kˣ) :=
  (nhds_basis_unitFiltration K).mem_of_mem trivial

theorem isOpen_unitFiltration (n : ℕ) : IsOpen (unitFiltration K n : Set Kˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (unitFiltration_mem_nhds _ _)

theorem isClosed_unitFiltration (n : ℕ) : IsClosed (unitFiltration K n : Set Kˣ) :=
  Subgroup.isClosed_of_isOpen _ (isOpen_unitFiltration _ _)

theorem isCompact_unitFiltration (n : ℕ) : IsCompact (unitFiltration K n : Set Kˣ) := by
  suffices h : IsCompact (unitFiltration K 0 : Set Kˣ) from
    h.of_isClosed_subset (isClosed_unitFiltration _ _) (unitFiltration_antitone K (Nat.zero_le n))
  have e : Units.val '' (unitFiltration K 0 : Set Kˣ) = Metric.sphere 0 1 := by
    ext y
    rw [Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx.1
    · intro h
      exact ⟨Units.mk0 y (norm_pos_iff.mp (by rw [h]; exact one_pos)),
        mem_unitFiltration_zero.mpr h, rfl⟩
  rw [Units.isEmbedding_val₀.isCompact_iff, e]
  exact isCompact_sphere _ _

instance (n : ℕ) : CompactSpace (unitFiltration K n) :=
  isCompact_iff_compactSpace.mp (isCompact_unitFiltration _ _)

end OAI.NumberTheory.Langlands
