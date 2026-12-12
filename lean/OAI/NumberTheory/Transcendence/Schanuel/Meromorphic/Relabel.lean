module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport
import OAI.NumberTheory.Transcendence.Curves.RCost.TaylorSplit

/-! # Gate when basepoints coincide; marking operations -/

@[expose] public noncomputable section

open Equiv Filter Topology
namespace OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
open Curves

universe u
variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {A : Cover L} {Z : Type u}
open scoped Matrix Matrix.Norms.L2Operator

open PowerSeries

lemma Point.good (p : Point A Z) :
    L.d.eval₂ (algebraMap k ℂ) p.z ≠ 0 :=
  mt (L.mem_poles ..).mpr p.base.property

namespace Build

private lemma convolution {i d : ℕ} (hi : i < d) (F G H : ℂ⟦X⟧) :
    ∑ r ∈ Finset.range d, coeff r (F * H) * coeff i (G * X ^ r) =
      coeff i (G * F * H) := by
  rw [← Finset.sum_range_add_sum_Ico _ hi]
  rw [mul_assoc G, mul_comm G (F * H), coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_eq_zero (s := Finset.Ico ..), add_zero]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_mul_X_pow', ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  · intro k hk
    rw [coeff_mul_X_pow', ite_eq_right (Nat.not_le_of_lt (Finset.mem_Ico.mp hk).1), mul_zero]

open scoped Classical in
lemma sheet_same (p : Point A Z) (x y : p.Sheets) (q : ℂ) (D j i : ℕ) (hi : i < 2*D) :
    sheet x.val y.val q D j i =
      if y = x then coeff i ((X + C (p.z-q)) ^ j) else 0 := by
  have dot : ∑ b : Fin A.deg, A.taylor y.val (A.basis b) *
      A.taylor x.val (A.traceDual A.basis b) = if y = x then 1 else 0 :=
    (A.isSplitting p.good).taylor.dot A.basis y x
  simp only [sheet, slot, x.property, y.property, sub_self, map_zero, add_zero,
    convolution hi, ← map_sum, ← Finset.sum_mul]
  rw [dot]
  split <;> simp

variable [DecidableEq Z]

lemma wave_same (hA : 0 < A.deg) (p : Point A Z) (q : ℂ) (D j i : ℕ) (hi : i < 2*D) :
    wave p p q D j i =
      coeff i ((X + C (p.z-q)) ^ j) • (1 : Matrix Z Z ℂ) := by
  classical
  have card : Fintype.card p.Sheets = A.deg := (A.isSplitting p.good).card
  simp [wave, sheet_same p _ _ q D j i hi, ite_smul, card, ← Nat.cast_smul_eq_nsmul ℂ,
    show (A.deg : ℂ) ≠ 0 by exact_mod_cast hA.ne']

end Build

def Point.relabel (p : Point A Z) (e f : Perm Z) : Point A Z :=
  ⟨p.base, fun x => f * p.mark x * e⁻¹⟩

lemma Point.relabel_one (p : Point A Z) (f : Perm Z) :
    p.relabel 1 f = p.shift f := by simp [relabel, shift]

lemma Point.shift_one (p : Point A Z) : p.shift 1 = p := by simp [shift]

lemma relabel_entry [DecidableEq Z]
    (e f g r s : Perm Z) (a b : Z) :
    ((g * r * e⁻¹) * (f * s * e⁻¹)⁻¹).pmat ℂ (g a) (f b) =
      (r * s⁻¹).pmat ℂ a b := by
  simp [Equiv.pmat_apply']
  rfl

namespace Build
variable [DecidableEq Z]

lemma wave_relabel_apply
    (p w : Point A Z) (e f g : Perm Z) (q : ℂ) (D j i : ℕ) (a b : Z) :
    wave (p.relabel e f) (w.relabel e g) q D j i (g a) (f b) =
      wave p w q D j i a b := by
  simp only [Point.relabel, wave, Matrix.sum_apply, Matrix.smul_apply, relabel_entry]
  rfl
end Build

open Build
variable [DecidableEq Z]

lemma exactTransport_relabel (p q : Point A Z) (e f g : Perm Z) (D : ℕ) :
    exactTransport (p.relabel e f) (q.relabel e g) D =
      Matrix.reindex (prodCongr (.refl _) g) (prodCongr (.refl _) f) (exactTransport p q D) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simpa using! wave_relabel_apply p q e f g q.z D j i (g.symm a) (f.symm b)

lemma exactTransport_shift (p q : Point A Z) (f g : Perm Z) (D : ℕ) :
    exactTransport (p.shift f) (q.shift g) D =
      Matrix.reindex (prodCongr (.refl _) g) (prodCongr (.refl _) f) (exactTransport p q D) := by
  simpa [Point.relabel_one] using exactTransport_relabel p q 1 f g D

lemma sheetTransport_shift [Fintype Z] (p : Point A Z) (q : ℂ) (D : ℕ) (w : Point A Z) (g : Perm Z) :
    sheetTransport p q D (w.shift g) = g.pmat ℂ * sheetTransport p q D w := by
  rw [Equiv.pmat_mul]
  ext a ⟨j,b⟩
  simpa [Point.relabel_one, Point.shift_one] using!
    wave_relabel_apply p w 1 1 g q D j 0 (g.symm a) b

lemma exactTransport_self (hA : 0 < A.deg) (p : Point A Z) (D : ℕ) :
    exactTransport p p D = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change wave p p p.z D j i a b = _
  rw [wave_same hA _ _ _ _ _ (by omega)]
  by_cases h : i = j <;> simp [coeff_X_pow, Matrix.one_apply, h]
  exact fun _ h' => h (Fin.ext h')

end OAI.NumberTheory.Transcendence.Schanuel.Meromorphic
