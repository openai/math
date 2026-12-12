module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport

/-!
# Sheet formula in varying scalar ring

`seat` and `join` implement `slot` and `sheet`. Inputs are section
evaluations in an arbitrary ring (not necessarily an algebra; not
even assumed linear).
-/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

namespace Build
open PowerSeries

section
variable {R S : Type*} [CommRing R] [CommRing S]

def seat (x : A → R) (b : A) (q : R) (j i : ℕ) : R :=
  coeff i (mk (fun n => x (A.hasse n b)) * (X + C (x A.t - q)) ^ j)

def join (x y : A → R) (q : R) (D j i : ℕ) : R :=
  ∑ b : Fin A.deg, ∑ r ∈ Finset.range (2*D),
    seat x (A.traceDual A.basis b) q j r * seat y (A.basis b) (x A.t) r i

variable (x y : A → R) (q : R)

lemma map_seat (b : A) (j i : ℕ) (f : R →+* S) :
    f (seat x b q j i) = seat (f ∘ x) b (f q) j i := by
  have e : map f (mk (fun n => x (A.hasse n b))) =
      mk (fun n => (f ∘ x) (A.hasse n b)) := by ext; simp
  rw [seat, seat, ← coeff_map, map_mul, e]
  simp

lemma map_join (D j i : ℕ) (f : R →+* S) :
    f (join x y q D j i) = join (f ∘ x) (f ∘ y) (f q) D j i := by
  simp [join, map_seat]

lemma seat_base (b : A) (i : ℕ) : seat x b q 0 i = x (A.hasse i b) := by
  simp [seat]

lemma seat_zero (b : A) (j : ℕ) : seat x b q j 0 = x b * (x A.t - q) ^ j := by
  simp [seat, coeff_zero_eq_constantCoeff]

lemma seat_rec (b : A) (j i : ℕ) :
    seat x b q (j+1) i =
      (if 1 ≤ i then seat x b q j (i-1) else 0) + seat x b q j i * (x A.t - q) := by
  have c (f : R⟦X⟧) : coeff i (f * X) = if 1 ≤ i then coeff (i-1) f else 0 := by
    simpa using coeff_mul_X_pow' f 1 i
  rw [seat, pow_succ, ← mul_assoc, mul_add, map_add, coeff_mul_C, c]
  rfl
end

variable [Algebra k ℂ]

lemma slot_eq (x : A.Pt (algebraMap k ℂ)) (b : A) (q j i) :
    slot x b q j i = seat x b q j i := by
  have hx : A.taylor x b = mk (fun n => x (A.hasse n b)) := by ext; simp [Cover.coeff_taylor]
  rw [slot, hx]
  rfl

lemma sheet_eq (x y : A.Pt (algebraMap k ℂ)) (q D j i) :
    sheet x y q D j i = join x y q D j i := by
  simp_rw [sheet, slot_eq]; rfl

/-- Germ of the sheet-level gate along any deformation of the input sheets. -/
lemma jet_sheet {x y : ℂ → A.Pt (algebraMap k ℂ)} {q : ℂ → ℂ} {z : ℂ}
    (hx : ∀ b, AnalyticAt ℂ (fun s => x s b) z)
    (hy : ∀ b, AnalyticAt ℂ (fun s => y s b) z) (hq : AnalyticAt ℂ q z)
    (D j i : ℕ) :
    AnalyticAt ℂ (fun s => sheet (x s) (y s) (q s) D j i) z ∧
    taylorSeries z (fun s => sheet (x s) (y s) (q s) D j i) =
      join (fun b => taylorSeries z (fun s => x s b))
        (fun b => taylorSeries z (fun s => y s b)) (taylorSeries z q) D j i := by
  let R := analyticAtSubalgebra z
  let g : R := join (fun b : A => (⟨_,hx b⟩ : R)) (fun b => ⟨_,hy b⟩) ⟨_,hq⟩ D j i
  have : g.val = fun s => sheet (x s) (y s) (q s) D j i := by
    funext s
    rw [sheet_eq]
    exact map_join _ _ _ _ _ _ ((Pi.evalRingHom _ s).comp R.val.toRingHom)
  rw [← this]
  exact ⟨g.property, map_join _ _ _ _ _ _ (taylorSeriesHom z).toRingHom⟩

lemma join_air_coeff (x y : A.Pt (algebraMap k ℂ)) (q D j i) :
    coeff i (join (C ∘ x) (A.taylor y) (C q) D j 0) =
      sheet x y q D j i := by
  have h (b : A) (r) :
      coeff i (seat (A.taylor y) b (C (A.z x)) r 0) =
        slot y b (A.z x) r i := by
    rw [seat_zero, Cover.taylor_t, slot, map_sub]
    congr 3
    abel
  simp only [join, ← map_seat, sheet, map_sum, coeff_C_mul]
  simp_rw [Function.comp_apply, show x A.t = A.z x from rfl, h, slot_eq]

end Build
end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
