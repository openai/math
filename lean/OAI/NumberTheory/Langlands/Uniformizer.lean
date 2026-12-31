module

public import OAI.NumberTheory.Langlands.LocalFieldIntegers

/-!
# Discrete valuation and uniformizers

* `ord K` : additive valuation with values in `WithTop ℤ`;
* `IsUnif` : uniformizer predicate;
* `uniformizer K` : a chosen uniformizer as an element of `Kˣ`;
* `ordInt` : order as an integer, with value zero at zero;
* `ordHom K` : continuous order homomorphism on `Kˣ`.
-/

noncomputable section

open IsLocalRing IsDiscreteValuationRing

namespace OAI.NumberTheory.Langlands

public section

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- A chosen uniformizer, in the ring of integers. -/
def uniformizerInt : integers K :=
  (exists_irreducible (integers K)).choose

theorem uniformizerInt_irreducible : Irreducible (uniformizerInt K) :=
  (exists_irreducible (integers K)).choose_spec

/-- A chosen uniformizer. -/
@[expose] def uniformizer : Kˣ :=
  Units.mk0 (uniformizerInt K : K) (fun h ↦
    (uniformizerInt_irreducible K).ne_zero (Subtype.ext h))

@[simp]
theorem coe_uniformizerInt : (uniformizerInt K : K) = uniformizer K := rfl

theorem norm_uniformizer_lt_one : ‖(uniformizer K : K)‖ < 1 :=
  integers.mem_maximalIdeal.mp (uniformizerInt_irreducible K).not_isUnit

/-- Radius `‖π‖ ^ n`, extended by zero at infinity. -/
@[expose] def ordRadius : WithTop ℤ → ℝ :=
  WithTop.recTopCoe 0 (fun n ↦ ‖(uniformizer K : K)‖ ^ n)

@[simp] theorem ordRadius_top : ordRadius K ⊤ = 0 := rfl

theorem ordRadius_coe (n : ℤ) :
    ordRadius K n = ‖(uniformizer K : K)‖ ^ n := rfl

theorem ordRadius_natCast (n : ℕ) :
    ordRadius K n = ‖(uniformizer K : K)‖ ^ n := by
  simpa using ordRadius_coe K (n : ℤ)

@[simp] theorem ordRadius_zero : ordRadius K 0 = 1 := by simpa using ordRadius_coe K 0

@[simp] theorem ordRadius_one : ordRadius K 1 = ‖(uniformizer K : K)‖ := by
  simpa using ordRadius_coe K 1

theorem ordRadius_add (m n : WithTop ℤ) :
    ordRadius K (m + n) = ordRadius K m * ordRadius K n := by
  cases m with
  | top => simp
  | coe m =>
    cases n with
    | top => simp
    | coe n =>
      rw [← WithTop.coe_add, ordRadius_coe, ordRadius_coe, ordRadius_coe,
        zpow_add₀ (norm_ne_zero_iff.mpr (uniformizer K).ne_zero)]

theorem ordRadius_strictAnti : StrictAnti (ordRadius K) := by
  have hp := norm_pos_iff.mpr (uniformizer K).ne_zero
  intro m n h
  cases m with
  | top => exact ((not_lt_of_ge le_top) h).elim
  | coe m =>
    cases n with
    | top => exact zpow_pos hp _
    | coe n =>
      exact zpow_right_strictAnti₀ hp (norm_uniformizer_lt_one K) (WithTop.coe_lt_coe.mp h)

private theorem exists_radius (x : K) : ∃ n, ordRadius K n = ‖x‖ := by
  by_cases h : x = 0
  · exact ⟨⊤, by simp [h]⟩
  obtain ⟨n, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible (uniformizerInt_irreducible K) h
  refine ⟨n, ?_⟩
  rw [ordRadius_coe]
  change _ = ‖((u : integers K) : K) * (uniformizer K : K) ^ n‖
  rw [norm_mul, integers.isUnit_iff.mp u.isUnit, one_mul, norm_zpow]

private def ordAux (x : K) : WithTop ℤ := (exists_radius K x).choose

private theorem ordAux_spec (x : K) : ordRadius K (ordAux K x) = ‖x‖ :=
  (exists_radius K x).choose_spec

/-- Discrete valuation, written additively. -/
def ord : AddValuation K (WithTop ℤ) :=
  AddValuation.of (ordAux K)
    ((ordRadius_strictAnti K).injective (by simp [ordAux_spec]))
    ((ordRadius_strictAnti K).injective (by simp [ordAux_spec]))
    (fun x y ↦ (ordRadius_strictAnti K).le_iff_ge.mp (by
      rw [(ordRadius_strictAnti K).antitone.map_min, ordAux_spec, ordAux_spec, ordAux_spec]
      exact IsUltrametricDist.norm_add_le_max _ _))
    (fun x y ↦ (ordRadius_strictAnti K).injective (by
      rw [ordRadius_add, ordAux_spec, ordAux_spec, ordAux_spec, norm_mul]))

variable {K}

@[simp] theorem ordRadius_ord (x : K) : ordRadius K (ord K x) = ‖x‖ :=
  ordAux_spec K x

theorem ord_le_ord {x y : K} : ord K x ≤ ord K y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord, ordRadius_ord]

theorem ord_lt_ord {x y : K} : ord K x < ord K y ↔ ‖y‖ < ‖x‖ := by
  rw [← (ordRadius_strictAnti K).lt_iff_gt, ordRadius_ord, ordRadius_ord]

theorem ord_eq_ord {x y : K} : ord K x = ord K y ↔ ‖x‖ = ‖y‖ := by
  rw [← (ordRadius_strictAnti K).injective.eq_iff, ordRadius_ord, ordRadius_ord]

theorem ord_nonneg {x : K} : 0 ≤ ord K x ↔ ‖x‖ ≤ 1 := by
  simpa using (ord_le_ord (x := 1) (y := x))

theorem ord_pos {x : K} : 0 < ord K x ↔ ‖x‖ < 1 := by
  simpa using (ord_lt_ord (x := 1) (y := x))

theorem ord_eq_zero {x : K} : ord K x = 0 ↔ ‖x‖ = 1 := by
  simpa using (ord_eq_ord (x := x) (y := 1))

theorem mem_integers_iff : ∀ {x : K}, x ∈ integers K ↔ 0 ≤ ord K x :=
  fun {_} ↦ ord_nonneg.symm

@[simp] theorem ord_uniformizer (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [IsUltrametricDist K] : ord K (uniformizer K : K) = 1 :=
  (ordRadius_strictAnti K).injective (by simp)

theorem integers.mem_maximalIdeal_pow {x : integers K} {n : ℕ} :
    x ∈ maximalIdeal (integers K) ^ n ↔ (n : WithTop ℤ) ≤ ord K x := by
  rw [← (ordRadius_strictAnti K).le_iff_ge, ordRadius_ord, ordRadius_natCast]
  have h : NormedField.valuation.Integers (integers K) :=
    Valuation.valuationSubring.integers _
  rw [← SetLike.mem_coe, h.maximalIdeal_pow_eq_setOfPred_le_v_algebraMap_pow
    (uniformizerInt_irreducible K) n]
  rfl

theorem integers.dvd_iff {x y : integers K} :
    x ∣ y ↔ ord K x ≤ ord K y := by
  rw [ord_le_ord]
  exact (Valuation.valuationSubring.integers NormedField.valuation).dvd_iff_le

theorem integers.associated_iff {x y : integers K} :
    Associated x y ↔ ord K x = ord K y := by
  rw [← dvd_dvd_iff_associated, dvd_iff, dvd_iff, le_antisymm_iff.symm]

/-- Uniformizer predicate. -/
@[expose] def IsUnif (π : K) : Prop := ord K π = 1

namespace IsUnif

theorem ord_eq {π : K} (h : IsUnif π) : ord K π = 1 := h

theorem ne_zero {π : K} (h : IsUnif π) : π ≠ 0 := by
  rw [← (ord K).ne_top_iff, h.ord_eq]
  exact WithTop.coe_ne_top

theorem norm_lt_one {π : K} (h : IsUnif π) : ‖π‖ < 1 := by
  rw [← ord_pos, h.ord_eq]
  exact WithTop.coe_lt_coe.mpr zero_lt_one

theorem mem_integers {π : K} (h : IsUnif π) : π ∈ integers K := h.norm_lt_one.le

theorem norm_eq {π : K} (h : IsUnif π) : ‖π‖ = ‖(uniformizer K : K)‖ := by
  rw [← ord_eq_ord, h.ord_eq, ord_uniformizer]

end IsUnif

variable (K)

theorem isUnif_uniformizer : IsUnif (uniformizer K : K) := ord_uniformizer K
theorem uniformizer_int : (uniformizer K : K) ∈ integers K := (uniformizerInt K).prop

variable {K}

theorem isUnif_iff {π : integers K} : IsUnif (π : K) ↔ Irreducible π := by
  have hh : ord K (uniformizerInt K) = 1 := ord_uniformizer K
  rw [IsUnif, ← hh, ← integers.associated_iff]
  exact ⟨fun h ↦ h.irreducible_iff.mpr (uniformizerInt_irreducible K),
    fun h ↦ associated_of_irreducible _ h (uniformizerInt_irreducible K)⟩

/-- Discrete valuation as an integer, with value zero at zero. -/
@[expose] def ordInt (x : K) : ℤ := (ord K x).untopD 0

@[simp]
theorem coe_ordInt {x : K} (h : x ≠ 0) :
    (ordInt x : WithTop ℤ) = ord K x := by
  unfold ordInt
  cases e : ord K x
  · exact (h ((ord K).top_iff.mp e)).elim
  · rfl

@[simp] theorem ordInt_zero : ordInt (0 : K) = 0 := by simp [ordInt]
@[simp] theorem ordInt_one : ordInt (1 : K) = 0 := by simp [ordInt]

theorem ordInt_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordInt (x * y) = ordInt x + ordInt y := by
  rw [← WithTop.coe_eq_coe, coe_ordInt (mul_ne_zero hx hy), WithTop.coe_add,
    coe_ordInt hx, coe_ordInt hy, AddValuation.map_mul]

theorem IsUnif.ordInt_eq {π : K} (h : IsUnif π) : ordInt π = 1 := by
  rw [← WithTop.coe_eq_coe, coe_ordInt h.ne_zero, h.ord_eq]
  rfl

theorem eventually_ord_eq {x : K} (hx : x ≠ 0) :
    ∀ᶠ y in nhds x, ord K y = ord K x := by
  simp_rw [ord_eq_ord]
  have h : Metric.sphere 0 ‖x‖ ∈ nhds x :=
    (IsUltrametricDist.isOpen_sphere 0 (norm_ne_zero_iff.mpr hx)).mem_nhds (by simp)
  filter_upwards [h] with y hy
  simpa using hy

variable (K)

@[simp] theorem ordInt_uniformizer : ordInt (uniformizer K : K) = 1 :=
  (isUnif_uniformizer K).ordInt_eq

/-- Order homomorphism on the multiplicative group. -/
@[expose] def ordHom : Kˣ →ₜ* Multiplicative ℤ where
  toFun u := Multiplicative.ofAdd (ordInt (u : K))
  map_one' := congrArg Multiplicative.ofAdd ordInt_one
  map_mul' x y := congrArg Multiplicative.ofAdd (ordInt_mul x.ne_zero y.ne_zero)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    apply ContinuousAt.congr_of_eventuallyEq
      (f := fun _ ↦ Multiplicative.ofAdd (ordInt (x : K))) continuousAt_const
    filter_upwards [Units.continuous_val.continuousAt.eventually (eventually_ord_eq x.ne_zero)]
      with y hy
    change ord K (y : K) = ord K (x : K) at hy
    exact congrArg (fun a ↦ Multiplicative.ofAdd (WithTop.untopD 0 a)) hy

variable {K}

theorem ordHom_apply (x : Kˣ) :
    ordHom K x = Multiplicative.ofAdd (ordInt (x : K)) := rfl

theorem ordInt_zpow (x : K) (n : ℤ) : ordInt (x ^ n) = n * ordInt x := by
  by_cases h : x = 0
  · subst x
    by_cases hn : n = 0
    · simp [hn]
    · simp [zero_zpow _ hn]
  lift x to Kˣ using isUnit_iff_ne_zero.mpr h
  simpa [ordHom_apply] using congrArg Multiplicative.toAdd (map_zpow (ordHom K) x n)

theorem IsUnif.ord_zpow {π : K} (h : IsUnif π) (n : ℤ) :
    ord K (π ^ n) = n := by
  rw [← coe_ordInt (zpow_ne_zero _ h.ne_zero), ordInt_zpow, h.ordInt_eq, mul_one]

theorem IsUnif.norm_eq_zpow {π : K} (h : IsUnif π) {x : K} (hx : x ≠ 0) :
    ‖x‖ = ‖π‖ ^ ordInt x := by
  rw [← norm_zpow, ← ord_eq_ord, h.ord_zpow, coe_ordInt hx]

theorem ordHom_surjective (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] : Function.Surjective (ordHom K) := by
  intro n
  refine ⟨uniformizer K ^ n.toAdd, ?_⟩
  simp [ordHom_apply, ordInt_zpow]

end

end OAI.NumberTheory.Langlands
