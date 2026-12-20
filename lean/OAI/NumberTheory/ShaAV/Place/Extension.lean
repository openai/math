module

public import OAI.NumberTheory.ShaAV.Statement.Place
public import Mathlib.NumberTheory.Padics.Complex
import OAI.NumberTheory.StrongArtin.Arithmetic.ClassicalPlaces

/-! # Embedding fields and completion maps at places

Following `StrongArtin.Arithmetic.Place` and
`StrongArtin.Arithmetic.ClassicalPlaces`; parts adapted from there. -/

@[expose] public section

noncomputable section

namespace SAV

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Place

theorem denseRange_completionMap (v : Place K) :
    DenseRange (algebraMap K v.Completion) := by
  cases v with
  | infinite v => exact OAI.NumberTheory.StrongArtin.infinite_dense v
  | finite v => exact v.denseRange_algebraMap K

instance (v : Place K) : CompleteSpace v.Completion := by
  cases v with
  | infinite v => exact inferInstanceAs (CompleteSpace v.Completion)
  | finite v => exact inferInstanceAs (CompleteSpace (v.adicCompletion K))

variable {E : Type} [NormedField E]

open scoped NNReal in
private theorem match_finite [IsUltrametricDist E] (f : K →+* E)
    (q : ℕ) (hq : q ≠ 0) (hq' : ‖(q : E)‖ < 1) :
    ∃ v : HeightOneSpectrum (𝓞 K), ∀ x : K,
      ‖FinitePlace.embedding v x‖ < 1 ↔ ‖f x‖ < 1 := by
  let φ : 𝓞 K →+* E := f.comp (algebraMap (𝓞 K) _)
  have small (x : 𝓞 K) : ‖φ x‖ ≤ 1 := by
    letI : Valued E ℝ≥0 := NormedField.toValued
    change Valued.v (f x) ≤ (1 : ℝ≥0)
    exact (Valuation.integer.integers _).isIntegral_iff_v_le_one.mp
      (x.prop.map f.toIntAlgHom).tower_top
  let I : Ideal (𝓞 K) :=
    { carrier := {x | ‖φ x‖ < 1}
      zero_mem' := by simp
      add_mem' := by
        rintro x y hx hy
        change ‖φ (x + y)‖ < 1
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt hx hy)
      smul_mem' := by
        rintro x y hy
        change ‖φ (x * y)‖ < 1
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (small x)).trans_lt hy }
  have mem (x) : x ∈ I ↔ ‖φ x‖ < 1 := Iff.rfl
  let v : HeightOneSpectrum (𝓞 K) := {
    asIdeal := I
    isPrime := by
      refine ⟨(Ideal.ne_top_iff_one _).mpr (by simp [mem]), ?_⟩
      intro x y
      rw [mem, mem, mem, map_mul, norm_mul]
      contrapose!
      exact fun h => one_le_mul_of_one_le_of_one_le h.1 h.2
    ne_bot := by
      have h : ↑q ∈ I := by simpa [mem] using hq'
      intro e
      rw [e, Ideal.mem_bot] at h
      exact (Nat.cast_ne_zero.mpr hq) h }
  refine ⟨v, fun x => ?_⟩
  obtain ⟨n, ⟨d, hd⟩, h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  have h₁ := (FinitePlace.norm_eq_one_iff_notMem K v d).mpr hd
  have h₂ : ‖f (algebraMap (𝓞 K) K d)‖ = 1 :=
    le_antisymm (small d) (not_lt.mp hd)
  rcases h with h|h
  · have h₃ := FinitePlace.norm_lt_one_iff_mem K v n
    change _ ↔ ‖f (algebraMap (𝓞 K) K n)‖ < 1 at h₃
    rwa [← h, map_mul, map_mul, norm_mul, norm_mul, h₁, h₂, mul_one, mul_one] at h₃
  · rw [← h, map_mul, norm_mul] at h₁ h₂
    exact iff_of_false
      (not_lt.mpr (h₁ ▸ mul_le_of_le_one_right (norm_nonneg _) (FinitePlace.norm_le_one ..)))
      (not_lt.mpr (h₂ ▸ mul_le_of_le_one_right (norm_nonneg _) (small n)))

/-- Infinite (archimedean) place. -/
def Arch (v : Place K) : Prop := ∃ w, v = .infinite w

@[simp]
theorem arch_infinite (w : InfinitePlace K) : (infinite w).Arch := ⟨w, rfl⟩

@[simp]
theorem not_arch_finite (w : HeightOneSpectrum (𝓞 K)) : ¬ (finite w).Arch := by
  rintro ⟨_, h⟩
  cases h

theorem norm_map_infinite (v : InfinitePlace K) (x) :
    ‖algebraMap K (infinite v).Completion x‖ = v x :=
  OAI.NumberTheory.StrongArtin.infinite_norm _ _

/-- Extensionality via topologically nilpotent elements (assuming the same archimedean kind). -/
theorem eq_of_lt_one {v w : Place K} (ha : v.Arch ↔ w.Arch)
    (h : ∀ x, ‖algebraMap K v.Completion x‖ < 1 ↔ ‖algebraMap K w.Completion x‖ < 1) :
    v = w := by
  cases v <;> cases w <;> simp at ha
  · simp only [norm_map_infinite] at h
    exact congrArg _ (InfinitePlace.eq_iff_isEquiv.mpr
      (AbsoluteValue.isEquiv_iff_lt_one_iff.mpr h))
  · refine congrArg _ (HeightOneSpectrum.ext (Ideal.ext fun x => ?_))
    rw [← FinitePlace.norm_lt_one_iff_mem K, ← FinitePlace.norm_lt_one_iff_mem K]
    exact h _

theorem exists_under (f : K →+* L) (w : Place L) :
    ∃ v : Place K, (v.Arch ↔ w.Arch) ∧
      ∀ x, ‖algebraMap K v.Completion x‖ < 1 ↔
        ‖algebraMap L w.Completion (f x)‖ < 1 := by
  cases w with
  | infinite w =>
    refine ⟨.infinite (w.comap f), by simp, fun x => ?_⟩
    rw [norm_map_infinite, norm_map_infinite, InfinitePlace.comap_apply]
  | finite w =>
    have hq := (FinitePlace.norm_lt_one_iff_mem L w _).mpr w.asIdeal.absNorm_mem
    rw [map_natCast, map_natCast] at hq
    obtain ⟨v, h⟩ := match_finite ((FinitePlace.embedding w).comp f)
      _ (lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm w)).ne' hq
    exact ⟨.finite v, by simp, h⟩

/-- Restriction of a place to a subfield. -/
def under (f : K →+* L) (w : Place L) : Place K :=
  (exists_under f w).choose

@[simp]
theorem arch_under (f : K →+* L) (w : Place L) : (w.under f).Arch ↔ w.Arch :=
  (exists_under f w).choose_spec.1

theorem under_lt_one (f : K →+* L) (w : Place L) (x) :
    ‖algebraMap K (w.under f).Completion x‖ < 1 ↔
      ‖algebraMap L w.Completion (f x)‖ < 1 :=
  (exists_under f w).choose_spec.2 x

/-- Transport of places along a field isomorphism (contravariant). -/
def underEquiv (e : K ≃+* L) : Place L ≃ Place K where
  toFun := under e
  invFun := under e.symm
  left_inv w := eq_of_lt_one (by simp) fun x => by simp [under_lt_one]
  right_inv v := eq_of_lt_one (by simp) fun x => by simp [under_lt_one]

end Place

/-- A number-field embedding over k induces a completion embedding over k. -/
theorem exists_place_map {k : Type} [Field k] [Algebra k K] [Algebra k L]
    (f : K →ₐ[k] L) (v : Place L) :
    ∃ (w : Place K) (g : w.Completion →ₐ[k] v.Completion),
      ∀ x, g (algebraMap K _ x) = algebraMap L _ (f x) := by
  let w := v.under f.toRingHom
  obtain ⟨g, -, h⟩ := OAI.NumberTheory.StrongArtin.exists_extend_field (algebraMap K w.Completion)
    ((algebraMap L v.Completion).comp f.toRingHom)
    w.denseRange_completionMap (fun x => (v.under_lt_one _ x).mp)
  change ∀ x, g (algebraMap K _ x) = algebraMap L _ (f x) at h
  refine ⟨w, { g with commutes' := ?_ }, h⟩
  intro x
  change g _ = _
  rw [IsScalarTower.algebraMap_apply k K, IsScalarTower.algebraMap_apply k L v.Completion,
    h, f.commutes]

/-- A number-field embedding into Cp extends to some completion. -/
theorem exists_place_cp {p : ℕ} [Fact p.Prime] (f : K →+* PadicComplex p) :
    ∃ (v : Place K) (g : v.Completion →+* PadicComplex p),
      Continuous g ∧ ∀ x, g (algebraMap K _ x) = f x := by
  have hp : ‖(p : PadicComplex p)‖ < 1 := by
    rw [← map_natCast (algebraMap (Padic p) (PadicComplex p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨w, h⟩ := Place.match_finite f p (Fact.out : p.Prime).ne_zero hp
  exact ⟨.finite w, OAI.NumberTheory.StrongArtin.exists_extend_field _ _ (Place.denseRange_completionMap _) (fun x => (h x).mp)⟩

end SAV
