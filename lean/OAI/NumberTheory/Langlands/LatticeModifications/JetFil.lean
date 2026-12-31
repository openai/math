module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil

/-!
# Jets and filtration
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [PerfectRing R p] [ZeroCast R p]

namespace JetRing

lemma of_eq_iff_fil (l : ℕ) (x y : WittVector p R) :
    of (l := l) x = of y ↔ (Laurent.of x - Laurent.of y).Fil l := by
  rw [of_eq_iff, Laurent.fil_of_sub_iff]; simp

lemma of_eq_zero_iff_dvd (l : ℕ) (x : WittVector p R) :
    of (l := l) x = 0 ↔ (p : WittVector p R) ^ l ∣ x := by
  rw [← map_zero JetRing.of, of_eq_iff_fil, map_zero, sub_zero, Laurent.fil_iff,
    Laurent.pz_natCast]
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w, Laurent.of_injective ?_⟩
    simp only [map_mul, map_pow, map_natCast]; exact h.symm
  · rintro ⟨w, rfl⟩; exact ⟨w, by simp⟩

lemma pow_eq_zero (l : ℕ) : (p : JetRing p l R) ^ l = 0 := by
  rw [← map_natCast JetRing.of, ← map_pow, of_eq_zero_iff_dvd]

end JetRing

variable {n : ℕ} {E : Type}

namespace MatFamily

lemma trunc_eq_iff (l : ℕ) (x y : MatFamily n E (WittVector p R)) :
    map (JetRing.of (l := l)) x = map JetRing.of y ↔ (laurent x - laurent y).Fil l := by
  constructor
  · intro h e i j
    exact (JetRing.of_eq_iff_fil l (x e i j) (y e i j)).mp
      (congrArg (fun z => z e i j) h)
  · intro h
    ext e i j : 2
    exact (JetRing.of_eq_iff_fil l (x e i j) (y e i j)).mpr (h e i j)

end MatFamily

namespace Gauge

lemma trunc_eq_iff (l : ℕ) (x y : Gauge n E (WittVector p R)) :
    trunc l x = trunc l y ↔ (matrix (laurent x) - matrix (laurent y)).Fil l :=
  matrix_injective.eq_iff.symm.trans (MatFamily.trunc_eq_iff l (matrix x) (matrix y))

lemma trunc_eq_one_iff (l : ℕ) (x : Gauge n E (WittVector p R)) :
    trunc l x = 1 ↔ (matrix (laurent x) - 1).Fil l := by
  rw [← map_one (trunc _), trunc_eq_iff, map_one, map_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
