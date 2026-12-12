module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Local
public import OAI.NumberTheory.Transcendence.MumfordTate.J.JordanArch
import OAI.NumberTheory.Transcendence.MumfordTate.J.JordanCorrection
import OAI.NumberTheory.Transcendence.Shared.MatrixUltra
import OAI.NumberTheory.Transcendence.MumfordTate.J.EmbCp

/-!
# Jordan identity in residue characteristic

The identity for finite matrix groups of order prime to p, now with coefficients
in the residue field of the algebraic closure of the p-adic field. Used in §J.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Jordan

noncomputable section

open Arith.Local IsLocalRing
open scoped Matrix.Norms.Elementwise MatrixUltra

variable (p : Nat.Primes)

private def inc : integers (Qpbar p) →+* ℂ_[p] :=
  (algebraMap (Qpbar p) _).comp (integers _).subtype

private lemma norm_inc (a : integers (Qpbar p)) : ‖inc p a‖ = ‖a‖ :=
  norm_algebraMap' _ (a : Qpbar p)

private lemma norm_nat (n : ℕ) (hn : ¬ p.val ∣ n) : ‖(n : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (inc p), norm_inc]
  refine (norm_le_one _).eq_or_lt.resolve_right ?_
  rw [← residue_eq_zero_iff_norm, map_natCast, CharP.cast_eq_zero_iff _ p.val]
  exact hn

variable {G : Type*} [Group G] [Finite G]

section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem lift_complex (hp : ¬ p.val ∣ Nat.card G) (r : G →* Matrix n n (kbar p)) :
    ∃ ρ : G →* Matrix n n ℂ, ∀ x y, ρ x = ρ y → r x = r y := by
  classical
  let I := RingHom.mapMatrix (m := n) (inc p)
  let R := RingHom.mapMatrix (m := n) (residue (integers (Qpbar p)))
  have b (X) : ‖I X‖ ≤ 1 :=
    (Matrix.norm_le_iff zero_le_one).mpr
      (fun i j => (norm_inc p (X i j)).trans_le (norm_le_one _))
  have key (X Y) : ‖I X - I Y‖ < 1 ↔ R X = R Y := by
    rw [← map_sub, Matrix.norm_lt_iff zero_lt_one, ← Matrix.ext_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    change ‖inc p (X i j - Y i j)‖ < 1 ↔ _
    rw [norm_inc]
    exact residue_eq_iff_norm.symm
  have surj : Function.Surjective R := by
    intro X
    refine ⟨Matrix.of (fun i j => (residue_surjective (X i j)).choose), ?_⟩
    exact Matrix.ext fun i j => (residue_surjective (X i j)).choose_spec
  let f (x : G) := if x = 1 then 1 else (surj (r x)).choose
  have hf (x) : R (f x) = r x := by
    unfold f
    split_ifs with h
    · rw [map_one, h, map_one]
    exact (surj _).choose_spec

  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hp
  have approx (x y) : ‖I (f (x * y)) - I (f x) * I (f y)‖ < 1 := by
    rw [← map_mul, key, map_mul, hf, hf, hf, map_mul]
  let : CompleteSpace (Matrix n n ℂ_[p]) :=
    (inferInstance : CompleteSpace (n → n → ℂ_[p]))
  obtain ⟨ρ, hρ⟩ := correction ℂ_[p] (norm_nat p _ hp)
    (fun x => I (f x)) (by simp [f]) (fun x => b _) approx
  refine ⟨(embCp p).mapMatrix.toMonoidHom.comp ρ, fun x y h => ?_⟩
  have he : ρ x = ρ y := Matrix.map_injective (embCp p).injective h
  rw [← hf, ← hf, ← key, ← sub_add_sub_cancel (I (f x)) (ρ x)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [norm_sub_rev]
    exact hρ x
  rw [he]
  exact hρ y

public theorem pow_commute_matrix (hp : ¬ p.val ∣ Nat.card G) (r : G →* Matrix n n (kbar p))
    (d : ℕ) (hd : Fintype.card n ≤ d) (x y : G) :
    Commute (r (x ^ bound d)) (r (y ^ bound d)) := by
  obtain ⟨ρ, hρ⟩ := lift_complex p hp r
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
  apply hρ
  rw [map_mul, map_mul]
  exact pow_commute_complex ρ d hd x y

end

public theorem not_dvd_card_range {H : Type*} [Group H] (ρ : G →* H)
    (hp : ∀ x, (∃ k : ℕ, x ^ p.val ^ k = 1) → ρ x = 1) :
    ¬ p.val ∣ Nat.card ρ.range := by
  obtain ⟨k, n, hn, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.card_pos (α := G)).ne'
    p.val p.prop.ne_one
  intro h
  have := Finite.of_surjective _ ρ.rangeRestrict_surjective
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p.val h
  obtain ⟨x, rfl⟩ := ρ.rangeRestrict_surjective y
  apply hn
  rw [← hy]
  refine orderOf_dvd_of_pow_eq_one ?_
  rw [← map_pow]
  exact Subtype.ext (hp _ ⟨k, by rw [← pow_mul, Nat.mul_comm, ← e]; exact pow_card_eq_one'⟩)

variable {V : Type*} [AddCommGroup V] [Module (kbar p) V] [Module.Finite (kbar p) V]

/-- A Jordan identity for finite group actions through prime-to-p quotients. -/
public theorem pow_commute (d : ℕ) (hd : Module.finrank (kbar p) V ≤ d)
    (ρ : G →* (V ≃ₗ[kbar p] V))
    (hp : ∀ x, (∃ k : ℕ, x ^ p.val ^ k = 1) → ρ x = 1)
    (x y : G) :
    Commute (ρ x ^ bound d) (ρ y ^ bound d) := by
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis (kbar p) V)
  let r : ρ.range →* Module.End (kbar p) V := {
    toFun x := x.val.toLinearMap
    map_one' := rfl
    map_mul' := fun _ _ => rfl
  }

  have := Finite.of_surjective _ ρ.rangeRestrict_surjective
  apply LinearEquiv.toLinearMap_injective
  change Commute (r (ρ.rangeRestrict x ^ bound d)) (r (ρ.rangeRestrict y ^ bound d))
  apply e.injective
  rw [map_mul, map_mul]
  exact pow_commute_matrix p (not_dvd_card_range p ρ hp) (e.toMonoidHom.comp r)
    d (by rwa [Fintype.card_fin]) (ρ.rangeRestrict x) (ρ.rangeRestrict y)

end
end OAI.NumberTheory.Transcendence.MumfordTate.J.Jordan
