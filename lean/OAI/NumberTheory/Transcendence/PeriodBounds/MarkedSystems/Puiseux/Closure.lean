module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Series
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Puiseux
import Mathlib.Data.ZMod.Basic

/-!
# Algebraic closure by Puiseux series

`residue_decomp` adapts the residue decomposition for Tate rings.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Series

open LaurentSeries

variable {k : Type*} [Field k]

private lemma residue_decomp (e : ℕ+) (x : k⸨X⸩) :
    x = ∑ i : ZMod e, HahnSeries.single (i.val : ℤ) 1 *
      expand e (contract e (HahnSeries.single (-(i.val : ℤ)) 1 * x)) := by
  ext j
  have h (i : ZMod e) : (e : ℤ) ∣ j - (i.val : ℤ) ↔ i = (j : ZMod e) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_single_mul,one_mul]
  rw [Finset.sum_eq_single_of_mem (j : ZMod e) (Finset.mem_univ _)]
  · rw [coeff_expand,ite_eq_left ((h _).mpr rfl),coeff_contract,
      Int.mul_ediv_cancel' ((h _).mpr rfl),HahnSeries.coeff_single_mul]
    simp
  · intro i _ hi
    rw [coeff_expand_of_not_dvd _ _ (mt (h _).mp hi)]

public lemma send_mem (S : Subring (Series k)) (h : ∀ y, send 1 y ∈ S)
    {e : ℕ+} (hv : var k e ∈ S) (x : k⸨X⸩) :
    send e x ∈ S := by
  rw [residue_decomp e x, map_sum]
  refine S.sum_mem fun i _ => ?_
  rw [map_mul, send_base]
  apply S.mul_mem _ (h _)
  simpa [var, ← map_pow, HahnSeries.single_pow] using S.pow_mem hv i.val

public lemma ext_send {R : Type*} [CommRing R] {p q : Series k →+* R}
    (h : ∀ y, p (send 1 y) = q (send 1 y)) {e : ℕ+} (hv : p (var k e) = q (var k e))
    (x : k⸨X⸩) : p (send e x) = q (send e x) :=
  send_mem (p.eqLocus q) h hv x

public instance : Algebra.IsIntegral k⸨X⸩ (Series k) where
  isIntegral x := by
    cases x with
    | of e x =>
      refine send_mem (integralClosure k⸨X⸩ (Series k)).toSubring (fun y => ?_) ?_ x
      · exact isIntegral_algebraMap
      · change IsIntegral k⸨X⸩ _
        apply IsAlgebraic.isIntegral
        apply IsAlgebraic.of_pow e.pos
        rw [var_pow_base]
        exact isAlgebraic_algebraMap _

variable [CharZero k] [IsAlgClosed k]

public instance : IsAlgClosure k⸨X⸩ (Series k) := .of_splits fun p _ _ => by
  obtain ⟨e, he⟩ := OAI.NumberTheory.Transcendence.MumfordTate.Puiseux.splits p
  have : algebraMap k⸨X⸩ (Series k) = (send e).comp (expand e).toRingHom :=
    (RingHom.ext (send_base e)).symm
  rw [this, ← Polynomial.map_map]
  exact he.map _

public instance : IsAlgClosed (Series k) := IsAlgClosure.isAlgClosed k⸨X⸩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Series
