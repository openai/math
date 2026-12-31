module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Film
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tiles
public import OAI.NumberTheory.Langlands.UOpsDual

/-!
# Conjugation on cell modes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


namespace Mode

def twin : Mode L → Mode L
  | scalar => scalar
  | blank h => blank h
  | wave X h => wave X.dual (fun e => h (by simpa using congrArg UDual.dual e))

variable (i : Mode L)

@[simp] lemma twin_twin : i.twin.twin = i := by
  cases i <;> simp [twin]

@[simp] lemma twin_scalar : (scalar : Mode L).twin = scalar := rfl

@[simp] lemma twin_scalar_iff : i.twin = scalar ↔ i = scalar := by
  cases i <;> simp [twin]

@[simp] lemma twin_e : i.twin.e = star i.e := by
  cases i with
  | scalar | blank => simp [twin, e]
  | wave X h =>
    simp only [twin, e, ← port_conj]
    congr 1
    ext x
    simpa [UDual.poly_one_apply] using congrArg ((X.dim : ℂ) * ·) (X.urep.char_inv x)

lemma e_injective : Injective (e (L := L)) := by
  intro i j h
  by_contra ne
  exact j.e_ne_zero (by simpa [h] using i.kill ne)

lemma partner (j : Mode L) : j.unit = star i.unit ↔ j = i.twin := by
  rw [← e_injective.eq_iff, twin_e,
    ← coe_e, ← coe_e, ← Reading.coe_star]
  exact DFunLike.coe_fn_eq

lemma twin_facet (u : Frame L) : i.twin.facet (star u) = star (i.facet u) := by
  simp [facet_def, Reading.conj_mul]

@[simp] lemma twin_offset : i.twin.offset = i.offset := by cases i <;> rfl

lemma twin_coeff (Λ : Measure (L.G × L.G)) : i.twin.coeff Λ = conj (i.coeff Λ) := by
  cases i with
  | scalar => simp [coeff]
  | blank h =>
    have e : ∀ x, conj (L.contrast x) = L.contrast x :=
      fun x => by
        rw [← Frame.coe_blank]
        exact DFunLike.congr_fun Frame.star_blank x
    simp [twin, coeff, ← integral_conj, e]
  | wave X _ =>
    have e : ∀ ab, relative X.dual ab = conj (relative X ab) := by
      intro ab
      simp only [relative]
      split
      · rw [UDual.char_dual]
        exact X.urep.char_inv _
      · simp
    simp [twin, coeff, ← integral_conj, e]

end Mode

def mate (p : Spot L) : Spot L := (p.1.twin, -p.2)

@[simp] lemma mate_mate (p : Spot L) : mate (mate p) = p := by simp [mate]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
