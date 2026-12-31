module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rank
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Patch
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Exceptions
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski.Reserve
import Mathlib.Algebra.CharP.Algebra

/-!
# Wronskian moment certificate (two:p:rank)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

variable {p : ℕ} [Fact p.Prime] {b r : ℕ}
    {S : Type} [CommRing S] {K : Type} [Field K]

private theorem injective_param (g : ℤ_[p] →+* K) (hp : (p : K) ≠ 0) :
    Function.Injective g := by
  rw [injective_iff_map_eq_zero]
  intro x
  contrapose!
  intro hx
  rw [PadicInt.unitCoeff_spec hx, map_mul, map_pow, map_natCast]
  exact mul_ne_zero ((Units.isUnit _).map g).ne_zero (pow_ne_zero _ hp)

/-- The columns still have full rank after any field specialization not killing s. -/
private theorem preserve_rank (P : Matrix (Fin r) (Fin b) S) (s : S)
    (cert : Certificate P b s) (g : S →+* K) (gs : g s ≠ 0) :
    ∃ L : Matrix (Fin b) (Fin r) K, (L * P.map g).det ≠ 0 := by
  obtain ⟨A, H, k, eq⟩ := cert.2
  have nz : g (A * P * H).det ≠ 0 := by
    rw [eq, det_smul, det_one, mul_one, map_pow, map_pow]
    exact pow_ne_zero _ (pow_ne_zero _ gs)
  rw [det_mul, map_mul, g.map_det] at nz
  refine ⟨A.map g, ?_⟩
  rw [← Matrix.map_mul]
  exact left_ne_zero_of_mul nz

theorem moment (f : ℤ_[p] →+* S) (P : Matrix (Fin r) (Fin b) S) (s : S)
    (hp : (p : S) ∣ s) (cert : Certificate P b s)
    {n : ℕ} (u : Fin n → ℤ_[p]) (hu : Function.Injective u) :
    Moment P s (fun i => f (u i)) := by
  let v := fun i => f (u i)
  let M := fun i => wr b r (v i) * P
  let c := n - b * (r - b)
  obtain ⟨k, L, h⟩ := patch (test M v c) s (by
    intro F _ g gs
    have nz : (p : F) ≠ 0 := by
      have dvd := map_dvd g hp
      rw [map_natCast] at dvd
      exact ne_zero_of_dvd_ne_zero gs dvd
    have inj := injective_param (g.comp f) nz
    let : CharZero F := charZero_of_injective_ringHom inj
    have injv : Function.Injective (g ∘ v) := inj.comp hu
    obtain ⟨A, hA⟩ := preserve_rank P s cert g gs
    obtain ⟨e, he, good⟩ := select _ A hA _ injv
    rw [map_test]
    refine test_minor _ _ injv e he (fun i => ?_)
    dsimp only [M]
    rw [Matrix.map_mul, map_wr]
    exact good i)
  rw [test_factor, ← Matrix.mul_assoc] at h
  exact ⟨L, _, k, h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
