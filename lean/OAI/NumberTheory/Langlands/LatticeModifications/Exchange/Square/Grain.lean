module

public import OAI.NumberTheory.Langlands.LatticeModifications.PaneSides
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Basic

/-! ## Two ink identities of an exchange square -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square

open Gauge (matrix)
open pair

variable {n : ℕ} {E A : Type} [CommRing A] {x y : Step n E}
    {d : Square n E A}
    (p : ℕ) (z : Aˣ) (hz : z.val = p)

include hz

private lemma scale (x : Step n E) :
    x.shrink z.val = ink p x false • matrix (x.diag z) := by
  unfold Step.diag ink
  cases h : x.down
  · let v := x.rev.shrinkUnit z
    change x.shrink z.val = p • matrix v⁻¹
    rw [← mul_one (x.shrink _), ← Gauge.matrix_mul_matrix_inv v, ← mul_assoc]
    change x.shrink z.val * x.rev.shrink z.val * matrix v⁻¹ = _
    rw [Step.shrink_mul_shrink_rev, smul_mul_assoc, one_mul,hz,Nat.cast_smul_eq_nsmul]
  · exact (one_smul ℕ _).symm

lemma ink_in (x : Step n E) (d : Square n E A) (f : Gauge n E A) :
    ink p x true • matrix (f * d.a) =
      matrix (f * x.diag z * d.g) * d.K' x z.val := by
  rw [K',scale p z hz,Step.diag_rev,
    show ink p x.rev false = ink p x true by simp [ink]]
  simp only [mul_smul_comm,smul_mul_assoc,← map_mul,mul_assoc,mul_inv_cancel_left]

lemma ink_out (h : d.Valid x y z.val z.val) (f : Gauge n E A) :
    ink p x false • matrix (f * x.diag z * d.g * y.diag z) =
      matrix (f * d.a * y.diag z) * d.T x z.val := by
  rw [mul_assoc f, mul_assoc f, valid_unit_iff.mp h, T, scale p z hz]
  simp only [mul_smul_comm,smul_mul_assoc,← map_mul,mul_assoc]

omit hz

lemma ink_K'_map {B : Type} [CommRing B] (f : A →+* B) (γ : A) :
    (d.map f).K' x (f γ) = MatFamily.map f (d.K' x γ) := by
  simp only [K', map, ← map_inv, Gauge.matrix_map, map_mul, Step.map_shrink]

lemma ink_T_map {B : Type} [CommRing B] (f : A →+* B) (γ : A) :
    (d.map f).T x (f γ) = MatFamily.map f (d.T x γ) := by
  simp only [T, map, Gauge.matrix_map, map_mul, Step.map_shrink]

lemma KT_diag {γ : A} (h : d.Valid x y γ γ) (reg : IsRegular γ) (e i) :
    d.T x γ e i i = d.K x γ e i i := by
  have a := (Step.across_iff_entries _).mp (h.across reg) e i i
  by_cases u : y.High e i
  · simpa [u] using a.2.symm
  · simpa [u] using a.1

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square
