module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle

/-! # Extending box solutions to the perfected sheet -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle
open Function Filter _root_.CategoryTheory Wall AG

variable {G : Ground} {ι : Type} {A : G.Alg} {coord : ι → A}
variable (N : Nozzle coord)
variable {B : Type} [CommRing B] [Algebra G.k B] [PerfectRing B G.p]

lemma agree (a b : A →ₐ[G.k] B) (h : ∀ c, a (N.map c) = b (N.map c)) (y : A) : a y = b y := by
  cases subsingleton_or_nontrivial B
  · exact Subsingleton.elim ..
  have := expChar_of_injective_algebraMap (algebraMap G.k B).injective G.p
  obtain ⟨e,n,c,l⟩ := N.powers y
  apply (iterateFrobeniusEquiv B G.p e).injective
  apply ((N.unit.map b).pow n).mul_right_cancel
  simp only [iterateFrobeniusEquiv_def]
  have ea := congrArg a l
  have eb := congrArg b l
  simp only [map_mul,map_pow,h] at ea eb
  exact ea.trans eb.symm

lemma extend (f : N.box →ₐ[G.k] B) (u : IsUnit (f N.h)) :
    ∃ g : A →ₐ[G.k] B, ∀ c, g (N.map c) = f c := by
  cases subsingleton_or_nontrivial B
  · exact ⟨default,fun _ => Subsingleton.elim ..⟩
  have := expChar_of_injective_algebraMap (algebraMap G.k B).injective G.p
  have : Nontrivial N.box := f.toRingHom.domain_nontrivial
  have : Nontrivial A := N.inj.nontrivial
  have := expChar_of_injective_algebraMap (algebraMap G.k A).injective G.p
  -- Graph argument as in PerfectLift
  let Lift (y : A) (z : B) (e : ℕ) := ∃ n : ℕ, ∃ c,
    y ^ (G.p ^ e) * N.map N.h ^ n = N.map c ∧ z ^ (G.p ^ e) * f N.h ^ n = f c
  have ex (y) : ∃ z, ∀ᶠ e in atTop, Lift y z e := by
    obtain ⟨e,n,c,l⟩ := N.powers y
    obtain ⟨w,hw⟩ := (u.pow n).exists_left_inv
    obtain ⟨z,hz⟩ := (iterateFrobeniusEquiv B G.p e).surjective (f c * w)
    have eq : z ^ (G.p ^ e) * f N.h ^ n = f c := by
      rw [iterateFrobeniusEquiv_def] at hz
      rw [hz,mul_assoc,hw,mul_one]
    refine ⟨z,?_⟩
    filter_upwards [eventually_ge_atTop e] with i hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    refine ⟨n * G.p ^ d,c ^ (G.p ^ d),?_,?_⟩
    · rw [pow_add,pow_mul,pow_mul,← mul_pow,l,map_pow]
    · rw [pow_add,pow_mul,pow_mul,← mul_pow,eq,map_pow]
  choose g hg using ex
  have eq (y z) (h : ∀ᶠ e in atTop, Lift y z e) : g y = z := by
    obtain ⟨e,⟨m,c,a,b⟩,n,d,i,j⟩ := ((hg y).and h).exists
    have k : c * N.h ^ n = d * N.h ^ m := N.inj (by
      simp only [map_mul,map_pow,← a,← i]; ring)
    apply (iterateFrobeniusEquiv B G.p e).injective
    apply (u.pow (m+n)).mul_right_cancel
    rw [iterateFrobeniusEquiv_def,iterateFrobeniusEquiv_def,pow_add,← mul_assoc,b,
      ← map_pow,← map_mul,k,map_mul,map_pow,map_pow,← j]
    ring
  have ext (c) : g (N.map c) = f c := eq _ _ (.of_forall fun e =>
    ⟨0,c ^ (G.p ^ e), by simp⟩)
  refine ⟨{ toFun := g
            map_zero' := by simpa using ext 0
            map_one' := by simpa using ext 1
            commutes' := fun x => by simpa using ext (algebraMap _ _ x)
            map_add' := ?_
            map_mul' := ?_ }, ext⟩
  all_goals
    intro y z
    apply eq
    filter_upwards [hg y,hg z]
    rintro e ⟨m,c,a,b⟩ ⟨n,d,i,j⟩
  · refine ⟨m+n,c*d,?_,?_⟩
    · rw [mul_pow,pow_add,map_mul,← a,← i]; ring
    · rw [mul_pow,pow_add,map_mul,← b,← j]; ring
  · refine ⟨m+n,c*N.h^n+d*N.h^m,?_,?_⟩ <;>
      simp only [map_add,map_mul,map_pow,add_pow_expChar_pow,pow_add,← a,← b,← i,← j] <;> ring

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle
