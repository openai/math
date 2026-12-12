module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Coords
import OAI.NumberTheory.Transcendence.Fields.Kaehler
import OAI.Algebra.PowerSeries.Derivation
import OAI.NumberTheory.Transcendence.Curves.Cover.Different

/-!
# Coordinate partials: proof

*Arithmetic estimates* L19513–15. Uses earlier results on field derivations, the coefficientwise
extension to power series, and the Leibniz rule on Laurent series.
Also adapting `OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic` (`mapHom`).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

variable {K : Type} [Field K] [CharZero K]

theorem nonempty_coords (hd : Algebra.trdeg ℚ K < Cardinal.aleph0) :
    Nonempty (Coords K) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ K
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_lt_aleph0_iff] at hd
  exact ⟨⟨s, _, hs⟩⟩

namespace Coords

theorem test_d (C : Coords K) (i : C.ι) : C.Test i (C.d i) :=
  Classical.epsilon_spec (Fields.exists_derivation C.tb.1 _)

theorem test_iff (C : Coords K) (i : C.ι) (D : Derivation ℚ K K) :
    C.Test i D ↔ D = C.d i :=
  ⟨fun h => Fields.deriv_ext C.tb (fun j => (h j).trans (C.test_d i j).symm),
   fun h => h ▸ C.test_d i⟩

theorem d_z (C : Coords K) [DecidableEq C.ι] (i j : C.ι) :
    C.d i (C.z j) = if i = j then 1 else 0 := by
  rw [C.test_d i j]
  split <;> simp_all

end Coords

open OAI.Algebra.PowerSeries

theorem coeff_baseA (D : Derivation ℚ K K) (f : K⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j (baseA D f) = D (PowerSeries.coeff j f) := by
  have h : ∃ d : Derivation ℚ K⟦X⟧ K⟦X⟧, ∀ g n,
      PowerSeries.coeff n (d g) = D (PowerSeries.coeff n g) :=
    ⟨coeffDeriv D, OAI.Algebra.PowerSeries.coeff_coeffDeriv D⟩
  exact Classical.epsilon_spec h f j

private lemma baseA_eq (D : Derivation ℚ K K) : baseA D = coeffDeriv D := by
  ext f j
  rw [coeff_baseA, OAI.Algebra.PowerSeries.coeff_coeffDeriv]

theorem baseA_C (D : Derivation ℚ K K) (x : K) :
    baseA D (PowerSeries.C x) = PowerSeries.C (D x) := by
  rw [baseA_eq, coeffDeriv_C]

theorem baseA_algebraMap (D : Derivation ℚ K K) (x : K) :
    baseA D (algebraMap _ _ x) = algebraMap _ _ (D x) := baseA_C D x

theorem baseA_X (D : Derivation ℚ K K) : baseA D PowerSeries.X = 0 := by
  rw [baseA_eq, coeffDeriv_X]

theorem dsA_baseA (D : Derivation ℚ K K) (f : K⟦X⟧) :
    dsA (baseA D f) = baseA D (dsA f) := by
  rw [baseA_eq]
  exact OAI.Algebra.PowerSeries.derivative_coeffDeriv D f

open HahnSeries LaurentSeries

private def coeffDer (D : Derivation ℚ K K) : Derivation ℚ K⸨X⸩ K⸨X⸩ where
  toFun x := x.map D
  map_add' x y := by ext; exact map_add D _ _
  map_smul' r x := by ext; exact D.map_smul r _
  map_one_eq_zero' := by
    ext i
    change D ((1 : K⸨X⸩).coeff i) = 0
    simp [coeff_one, apply_ite D]
  leibniz' x y := by
    have ho (z : K⸨X⸩) : HasOrder (z.map D) z.order :=
      hasOrder_iff.mpr fun i hi => show D (z.coeff i) = 0 by
        rw [(hasOrder_order z).coeff_eq_zero hi, map_zero]
    change (x*y).map D = x * y.map D + y * x.map D
    rw [mul_comm y]
    ext i
    rw [coeff_add]
    change D ((x*y).coeff i) = _
    have hx := hasOrder_order x
    have hy := hasOrder_order y
    rw [hx.coeff_mul hy, map_sum, hx.coeff_mul (ho y), (ho x).coeff_mul hy,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm _ (D (x.coeff j))]
    rfl

theorem coeff_baseLaurent (D : Derivation ℚ K K) (f : K⸨X⸩) (j : ℤ) :
    (baseLaurent D f).coeff j = D (f.coeff j) := by
  have h : ∃ d : Derivation ℚ K⸨X⸩ K⸨X⸩, ∀ g n, (d g).coeff n = D (g.coeff n) :=
    ⟨coeffDer D, fun _ _ => rfl⟩
  exact Classical.epsilon_spec h f j

theorem baseLaurent_coe (D : Derivation ℚ K K) (f : K⟦X⟧) :
    baseLaurent D f = ↑(baseA D f) := by
  ext j
  rw [coeff_baseLaurent, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split
  · exact map_zero D
  · exact (coeff_baseA D _ _).symm

private def varDer : Derivation K K⸨X⸩ K⸨X⸩ where
  toLinearMap := derivative K
  map_one_eq_zero' := by
    simpa using derivative_leibniz (1 : K⸨X⸩) 1
  leibniz' x y := by
    rw [derivative_leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem coeff_dsLaurent (f : K⸨X⸩) (j : ℤ) :
    (dsLaurent f).coeff j = (j + 1 : K) * f.coeff (j+1) := by
  have h : ∃ d : Derivation ℚ K⸨X⸩ K⸨X⸩, ∀ g (i : ℤ),
      (d g).coeff i = (i+1 : K) * g.coeff (i+1) := by
    refine ⟨varDer.restrictScalars ℚ, fun g i => ?_⟩
    change (derivative K g).coeff i = _
    simp [derivative_apply, hasseDeriv_coeff, zsmul_eq_mul]
  exact Classical.epsilon_spec h f j

theorem dsLaurent_coe (f : K⟦X⟧) :
    dsLaurent (f : K⸨X⸩) = ↑(PowerSeries.derivative (R := K) f) := by
  ext j
  rw [coeff_dsLaurent, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  rcases lt_trichotomy j (-1) with h | rfl | h
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), mul_zero]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show (j+1).natAbs = j.natAbs + 1 by omega]
    lift j to ℕ using by omega
    simp [PowerSeries.coeff_derivative, mul_comm]

theorem dsLaurent_coe' (f : K⟦X⟧) :
    dsLaurent (f : K⸨X⸩) = ↑(dsA f) := dsLaurent_coe f

theorem compass : Compass :=
  fun _ _ _ => ⟨nonempty_coords, Coords.test_iff, fun D =>
    ⟨baseA_algebraMap D, coeff_baseA D, baseLaurent_coe D, coeff_baseLaurent D⟩,
    dsLaurent_coe', coeff_dsLaurent⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
