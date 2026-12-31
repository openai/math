module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dressed
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil

/-!
# Virtually p jet actions: lifting through augmentation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

section
variable {R : Type} [Ring R] (p : ℕ)

lemma quadratic (a : R) (n : ℕ) : ∃ b, (1+a)^n = 1 + n*a + a*a*b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,h⟩ := ih
    refine ⟨n + b*(1+a),?_⟩
    rw [pow_succ,h,Nat.cast_succ,mul_add,mul_one,add_mul,add_mul,one_mul,
      mul_add (a*a), ← Nat.cast_commute n (a*a), ← mul_assoc,
      add_mul,one_mul, ← mul_assoc (a*a), mul_add,mul_one]
    abel

lemma bin_step (x : R) (n : ℕ) :
    ∃ y, (1+ p*x) ^ (p^n) = 1 + (p:R)^(n+1)*y := by
  induction n with
  | zero => exact ⟨x,by simp⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,k⟩ := quadratic ((p:R)^(n+1)*a) p
    refine ⟨a + a*(p^n*a)*b, ?_⟩
    rw [pow_succ, pow_mul, h, k, mul_add _ a,
      ← mul_assoc (p:R), ← pow_succ']
    rw [← add_assoc]
    congr 1
    rw [pow_succ _ (n+1), pow_succ']
    simp only [mul_assoc]
    rw [← mul_assoc a (p:R), ← Nat.cast_commute p a, mul_assoc]

end

open AG

variable {R : Ground} {l n : ℕ} {A : R.Alg} [PerfectRing A R.p]

open _root_.CategoryTheory

lemma aug {hl : 0 < (l:ℕ∞)} {x : R.Jet l A} (h : R.digit₀ hl A x = 0) : (R.p:R.Jet l A) ∣ x := by
  obtain ⟨x,rfl⟩ := JetRing.of_surjective x
  rw [Ground.digit₀,RingHom.comp_apply,JetRing.residue_of] at h
  have h₀ : x.coeff 0 = 0 :=
    ((CategoryTheory.forget (CommAlgCat R.k)).mapIso
      (asIso (core.proj R.p A))).toEquiv.injective (h.trans
        (map_zero (core.proj R.p A).hom).symm)
  have hd := (JetRing.of_eq_zero_iff_dvd 1 x).mp (by
    rw [← map_zero JetRing.of, JetRing.of_eq_iff]
    intro i hi
    have : i < 1 := by exact_mod_cast hi
    obtain rfl : i = 0 := by omega
    rw [h₀,WittVector.zero_coeff])
  rw [pow_one] at hd
  rw [← map_natCast JetRing.of]
  exact map_dvd JetRing.of hd

public lemma aug_pow {hl : 0 < (l:ℕ∞)} {x : Matrix (Fin n) (Fin n) (R.Jet l A)}
    (h : x.map (R.digit₀ hl A) = 1) :
    x^(R.p^l) = 1 := by
  have d (i j) : (R.p:R.Jet l A) ∣ (x-1) i j := by
    apply aug (hl := hl)
    rw [Matrix.sub_apply,map_sub,sub_eq_zero]
    change x.map (R.digit₀ hl A) i j = _
    rw [h]
    simp only [Matrix.one_apply]
    split <;> simp
  choose y hy using d
  have e : x = 1 + R.p * Matrix.of y := by
    rw [add_comm, ← sub_eq_iff_eq_add, ← nsmul_eq_mul]
    ext i j
    rw [Matrix.smul_apply,nsmul_eq_mul, hy]
    rfl
  obtain ⟨z,hz⟩ := bin_step R.p (Matrix.of y) l
  have v := congrArg (algebraMap (R.Jet l A) (Matrix (Fin n) (Fin n) (R.Jet l A)))
    (JetRing.pow_eq_zero l)
  rw [map_pow,map_natCast,map_zero] at v
  rw [e,hz,pow_succ,v,zero_mul,zero_mul,add_zero]

lemma strict_nil {k : Type} [CommRing k] (x : Matrix (Fin n) (Fin n) k)
    (h : ∀ i j, j ≤ i → x i j = 0) : x^n = 0 := by
  have e (m : ℕ) (i j : Fin n) (hij : j.val < i.val + m) : (x^m) i j = 0 := by
    induction m generalizing j with
    | zero =>
      have : i ≠ j := by omega
      rw [pow_zero,Matrix.one_apply,ite_eq_right this]
    | succ m ih =>
      rw [pow_succ,Matrix.mul_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases he : j ≤ u
      · rw [h _ _ he,mul_zero]
      · rw [ih u (by omega), zero_mul]
  ext i j
  exact e n i j (by omega)


public lemma strict_pow {hl : 0 < (l:ℕ∞)} {x : Matrix (Fin n) (Fin n) (R.Jet l A)}
    (h : ∀ i j, j ≤ i → (x.map (R.digit₀ hl A) - 1) i j = 0) :
    x^(R.p^(n+l)) = 1 := by
  rw [pow_add,pow_mul]
  apply aug_pow (hl := hl)
  cases subsingleton_or_nontrivial (Matrix (Fin n) (Fin n) A)
  · exact Subsingleton.elim ..
  have : CharP (Matrix (Fin n) (Fin n) A) R.p := by
    constructor
    intro m
    let φ := algebraMap R.k (Matrix (Fin n) (Fin n) A)
    rw [← map_natCast φ, ← map_zero φ, φ.injective.eq_iff, CharP.cast_eq_zero_iff R.k R.p]
  have hn : n ≤ R.p^n := (Nat.lt_pow_self (Fact.out : R.p.Prime).one_lt).le
  have e := pow_eq_zero_of_le hn (strict_nil _ h)
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _),one_pow,sub_eq_zero] at e
  rw [Matrix.map_pow]
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
