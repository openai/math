module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.FieldSample.Sample
import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
import OAI.NumberTheory.Langlands.Tilt.TiltClosed
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Unramified alphabets exist

Take the finite field in tilted Cp and project into the mod-p ball via sharp.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open MT
variable {p d : ℕ} [Fact p.Prime]

private lemma via_map (K : Type) [Field K] [Fintype K] (f : K →+* Ball p 1)
    (c : Nat.card K = p ^ d) : Nonempty (FieldSample p d) := by
  let A := Sample.ofMap f
  let g : K →+* A := A.codRestrict f (fun x => ⟨x, rfl⟩)
  have surj : Function.Surjective g := by
    intro a
    obtain ⟨x, hx⟩ := A.mem a
    exact ⟨x, A.injective hx⟩
  have red : Function.Surjective ((A.reduce (Nat.zero_le 1)).comp g) :=
    (A.reduce_surj _).comp surj
  refine ⟨⟨A, ?_, ?_, ?_, ?_⟩⟩
  · exact (Nat.card_congr (Equiv.ofBijective g ⟨g.injective, surj⟩)).symm.trans c
  · have : Nat.card A.residue = p ^ d :=
      (Nat.card_congr (Equiv.ofBijective _ ⟨RingHom.injective _, red⟩)).symm.trans c
    rw [Sample.width, this, Nat.cast_pow, Real.log_pow]
  · intro a; obtain ⟨x, rfl⟩ := surj a
    rw [← c, Nat.card_eq_fintype_card, ← map_pow, FiniteField.pow_card]
  · refine ⟨exists_pair_ne _, mul_comm, ?_⟩
    intro a ha
    obtain ⟨x, rfl⟩ := surj a
    have hx : x ≠ 0 := by rintro rfl; exact ha (map_zero g)
    exact ⟨g x⁻¹, by rw [← map_mul, mul_inv_cancel₀ hx, map_one]⟩

private lemma fieldEmbedding (K : Type) [Field K] [Algebra (ZMod p) K] [Fintype K] :
    Nonempty (K →+* Ball p 1) := by
  let : Algebra (ZMod p) (Tilt p (Cp p)) := ZMod.algebra _ _
  let f := (IsAlgClosed.lift : K →ₐ[ZMod p] Tilt p (Cp p)).toRingHom
  have h (x : K) : ‖f x‖ ≤ 1 := by
    by_contra! hx
    have bad := pow_lt_pow_right₀ hx (Fintype.one_lt_card (α := K))
    rw [pow_one, ← norm_pow, ← map_pow, FiniteField.pow_card] at bad
    exact lt_irrefl _ bad
  exact ⟨(WChip.sharp p).comp (f.codRestrict (unitBall _) h)⟩

public theorem fieldSample (p : ℕ) [Fact p.Prime] {d : ℕ} (hd : 0 < d) :
    Nonempty (FieldSample p d) := by
  let := Fintype.ofFinite (GaloisField p d)
  obtain ⟨f⟩ := fieldEmbedding (p := p) (GaloisField p d)
  exact via_map _ f (GaloisField.card p _ hd.ne')

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
