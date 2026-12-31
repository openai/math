module

public import OAI.NumberTheory.Langlands.LatticeModifications.Perturb

/-! # Complete depth filtrations on gauge groups -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth

open Gauge

variable {n : ℕ} {E R : Type} [CommRing R] {I : ℝ → Ideal R}

lemma sep_gauge (h : CompleteDepth I) {x y : Gauge n E R}
    (hc : ∀ s : ℝ, 0 < s → Congr (I s) x y) : x = y := by
  apply matrix_injective
  ext e i j
  exact sub_eq_zero.mp (h.sep _ (fun s hs => congr_iff.mp (hc s hs) e i j))

section
variable (h : CompleteDepth I) (s : ℕ → ℝ) (mono : Monotone s) (pos : 0 < s 0)
  (top : ∀ b : ℝ, ∃ m, b ≤ s m)
local notation "q" m:max => MatFamily.map (Ideal.Quotient.mk (I (s m)))

include h top in
private lemma sep_mat {a b : MatFamily n E R}
    (hc : ∀ m, (q m) a = (q m) b) : a = b := by
  ext e i j
  apply sub_eq_zero.mp
  apply h.sep
  intro t _
  obtain ⟨m, hm⟩ := top t
  apply h.anti hm
  rw [← Ideal.Quotient.eq]
  exact congrArg (fun z => z e i j) (hc m)

include h mono pos top


private lemma complete_mat (x : ℕ → Gauge n E R)
    (hx : ∀ m, Congr (I (s m)) (x (m+1)) (x m)) :
    ∃ a : MatFamily n E R, ∀ m, (q m) a = (q m) (matrix (x m)) := by
  choose a ha using fun (e : E) (i j : Fin n) =>
    h.complete s mono pos top (fun m => matrix (x m) e i j)
      (fun m => congr_iff.mp (hx m) e i j)
  exact ⟨(fun e => Matrix.of (a e)), fun m =>
    funext fun e => Matrix.ext fun i j => Ideal.Quotient.eq.mpr (ha e i j m)⟩

lemma complete_gauge (x : ℕ → Gauge n E R)
    (hx : ∀ m, Congr (I (s m)) (x (m+1)) (x m)) :
    ∃ y, ∀ m, Congr (I (s m)) y (x m) := by
  obtain ⟨a, ha⟩ := complete_mat h s mono pos top x hx
  obtain ⟨b, hb⟩ := complete_mat h s mono pos top (fun m => (x m)⁻¹)
    (fun m => (hx m).inv)
  have hab : a * b = 1 := sep_mat h s top fun m => by
    rw [map_mul, ha, hb, ← map_mul, matrix_mul_matrix_inv]
  have hba : b * a = 1 := sep_mat h s top fun m => by
    rw [map_mul, ha, hb, ← map_mul, matrix_inv_mul_matrix]
  exact ⟨ofMatrix a b hab hba, fun m => matrix_injective (ha m)⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth
