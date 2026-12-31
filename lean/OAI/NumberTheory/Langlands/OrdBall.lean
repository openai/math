module

public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Nonarchimedean balls indexed by additive valuations
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

variable (K)

/-- Ball of elements of valuation at least n. -/
@[expose] def ordBall (n : ℤ) : AddSubgroup K where
  carrier := {x | n ≤ ord K x}
  zero_mem' := by simp
  add_mem' hx hy := (le_min hx hy).trans ((ord K).map_add _ _)
  neg_mem' := by simp

theorem ordBall_antitone : Antitone (ordBall K) :=
  fun _ _ h _ hx ↦ (WithTop.coe_le_coe.mpr h).trans hx

variable {K} {x y : K} {m n : ℤ}

theorem mem_ordBall : x ∈ ordBall K n ↔ n ≤ ord K x := Iff.rfl

theorem mem_ordBall_iff_ordInt (hx : x ≠ 0) : x ∈ ordBall K n ↔ n ≤ ordInt x := by
  rw [mem_ordBall, ← coe_ordInt hx, WithTop.coe_le_coe]

theorem ordBall_mul (hx : x ∈ ordBall K m) (hy : y ∈ ordBall K n) :
    x * y ∈ ordBall K (m+n) := by
  rw [mem_ordBall, AddValuation.map_mul, WithTop.coe_add]
  exact add_le_add (mem_ordBall.mp hx) (mem_ordBall.mp hy)

theorem mul_mem_ordBall (hx : x ≠ 0) :
    x * y ∈ ordBall K n ↔ y ∈ ordBall K (n - ordInt x) := by
  by_cases hy : y = 0
  · simp [hy]
  rw [mem_ordBall_iff_ordInt (mul_ne_zero hx hy), mem_ordBall_iff_ordInt hy,
    ordInt_mul hx hy]
  omega

theorem ordBall_image_mul (hx : x ≠ 0) (n : ℤ) :
    (x * ·) '' (ordBall K n : Set K) = ordBall K (ordInt x + n) := by
  ext y
  obtain ⟨z, rfl⟩ : ∃ z, x*z = y := ⟨x⁻¹*y, mul_inv_cancel_left₀ hx _⟩
  simp [hx, mul_mem_ordBall hx]

theorem exists_mem_ordBall (x : K) : ∃ n, x ∈ ordBall K n := by
  use ordInt x
  by_cases hx : x = 0
  · simp [hx]
  · exact (mem_ordBall_iff_ordInt hx).mpr le_rfl

theorem mem_ordBall_iff_norm :
    x ∈ ordBall K n ↔ ‖x‖ ≤ ordRadius K n := by
  rw [mem_ordBall, ← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord]

variable (K)

theorem ordBall_strictAnti : StrictAnti (ordBall K) := by
  intro m n h
  refine lt_of_le_not_ge (ordBall_antitone K h.le) fun he ↦ ?_
  have hmem (k) : (uniformizer K : K) ^ m ∈ ordBall K k ↔ k ≤ m := by
    rw [mem_ordBall, (isUnif_uniformizer K).ord_zpow, WithTop.coe_le_coe]
  exact h.not_ge ((hmem n).mp (he ((hmem m).mpr le_rfl)))

theorem coe_ordBall_zero : (ordBall K 0 : Set K) = integers K :=
  Set.ext fun _ ↦ mem_integers_iff.symm

theorem coe_ordBall (n : ℤ) : (ordBall K n : Set K) = Metric.closedBall 0 (ordRadius K n) := by
  ext; simp [mem_ordBall_iff_norm]

theorem isCompact_ordBall (n : ℤ) : IsCompact (ordBall K n : Set K) := by
  rw [coe_ordBall]; exact isCompact_closedBall _ _

theorem ordBall_mem_nhds (n : ℤ) : (ordBall K n : Set K) ∈ 𝓝 (0 : K) := by
  rw [coe_ordBall, ordRadius_coe]
  exact Metric.closedBall_mem_nhds _ (zpow_pos (norm_pos_iff.mpr (Units.ne_zero _)) _)

theorem isOpen_ordBall (n : ℤ) : IsOpen (ordBall K n : Set K) :=
  (ordBall K n).isOpen_of_mem_nhds (ordBall_mem_nhds K n)

theorem nhds_basis_ordBall : (𝓝 (0 : K)).HasBasis (fun _ ↦ True) (fun n ↦ ordBall K n) := by
  constructor
  intro U
  constructor
  · intro h
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (norm_uniformizer_lt_one K)
    refine ⟨n, trivial, ?_⟩
    rw [coe_ordBall, ordRadius_coe, zpow_natCast]
    exact (Metric.closedBall_subset_ball hn).trans hsub
  · rintro ⟨n, -, h⟩; exact mem_of_superset (ordBall_mem_nhds K n) h

end OAI.NumberTheory.Langlands
