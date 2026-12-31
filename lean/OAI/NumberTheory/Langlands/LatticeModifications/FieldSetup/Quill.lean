module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Timbre
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Instrument

/-! Auxiliary basis and power factorization. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Scope Matrix MGL Coil Digit
local notation "sc" => GeneralLinearGroup.scalar
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {i : S.clock.Aux} {d : S.Dial}

namespace Quill

variable {n : ℕ} {R : Type} [CommRing R]

lemma map_contra {A : Type} [CommRing A] (e : A →+* R) (a : MGL n A) :
    mg e (contragredient a) = contragredient (mg e a) := by
  rw [contragredient_apply, contragredient_apply, ← map_inv]
  rfl

def focus (x : Rˣ) (r : Fin n) := if r.val = 0 then x else 1

lemma diag (s : Step n Unit) (rank : s.rank = 1) (down : s.down) (x : Rˣ) :
    s.diag x () = gdiag (focus x) := by
  apply Units.ext
  change Gauge.matrix (s.diag x) () = _
  rw [s.matrix_diag, val_gdiag]
  congr 1
  funext r
  simp [rank, down, focus]
  split <;> simp_all

private lemma contra (f : Fin n → Rˣ) :
    contragredient (gdiag f) = gdiag f⁻¹ := by
  rw [contragredient_apply, ← map_inv]
  apply Units.ext
  rw [val_transpose, val_gdiag, diagonal_transpose]

private lemma scalar (x : Rˣ) :
    sc (Fin n) x = gdiag (fun _ => x) := by rfl

theorem factor (early : d.a₁ i ≤ d.a₂ i)
    (b : MGL (S.aux.dim i + 1) R) (x : Rˣ) (v : ℝ) :
    sc _ (x ^ d.volume i v) *
        (if v ∈ Set.Ioc (d.a₁ i) (d.a₂ i) then
          contragredient (b * gdiag (focus x)) else 1) =
      (if v ∈ Set.Ioc (d.a₁ i) (d.a₂ i) then contragredient b else 1) *
        gdiag (fun r => x ^ S.auxBeat i d v r) := by
  split
  · rename_i h
    rw [map_mul, contra, ← mul_assoc, GeneralLinearGroup.scalar_commute,
      mul_assoc, scalar, ← map_mul]
    congr 2
    funext r
    simp only [Pi.mul_apply, Pi.inv_apply, focus, auxBeat, Dial.volume,
      ite_eq_left h.2, ite_eq_right (not_le.mpr h.1)]
    by_cases hr : r.val = 0
    · rw [ite_eq_left hr, ite_eq_left hr, zero_add, pow_add, pow_one]
      rw [mul_comm x, mul_assoc, mul_inv_cancel, mul_one]
    · simp [hr]
  · rename_i h
    rw [mul_one, one_mul, scalar]
    congr 1
    funext r
    have : v ≤ d.a₁ i ↔ v ≤ d.a₂ i :=
      ⟨fun e => e.trans early, fun e => not_lt.mp fun e' => h ⟨e',e⟩⟩
    simp [auxBeat, Dial.volume, this]

end Quill
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
