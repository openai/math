module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Composite
public import OAI.NumberTheory.RankCircuits.XL.Auto.Spherical

/-!
# Composite operators on spherical vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  {q : Primes} {n : ℕ} {x : X}

lemma HecN_mem (W : AddSubgroup X) (hx : x ∈ W)
    (h : ∀ q : Primes, q.val ∣ n → ∀ y ∈ W, Hec q y ∈ W) :
    HecN n x ∈ W := by
  induction n using Euler.induction with
  | zero => simp
  | one => simpa
  | step q n _ i j =>
    rw [HecN_prime_mul]
    apply W.sub_mem
    · exact h q (dvd_mul_right ..) _ (i fun p d => h p (dvd_mul_of_dvd_right d _))
    · split
      · next e =>
          exact W.nsmul_mem (j e (fun p d =>
            h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))) _
      · exact W.zero_mem

lemma Sph.hecN (h : Sph q x) (n : ℕ) : Sph q (HecN n x) := by
  apply HecN_mem (stableGroup X q ⊤) h
  intro p _ y hy
  rcases eq_or_ne q p with rfl|ne
  · exact Sph.hec hy
  exact Stable.Hec_away hy ne

lemma Centered.hecN (h : Centered x) (n : ℕ) : Centered (HecN n x) :=
  HecN_mem (centeredGroup X) h (fun _ _ _ hy => Centered.Hec hy)

lemma Stable.HecN_away {U : Subgroup (Kq q)} (h : Stable q U x) (d : ¬ q.val ∣ n) :
    Stable q U (HecN n x) :=
  HecN_mem (stableGroup X q U) h (fun p e _ hy =>
    Stable.Hec_away hy (by rintro rfl; exact d e))

lemma New.HecN_away {r : ℕ} (h : New q r x) (d : ¬ q.val ∣ n) :
    New q r (HecN n x) :=
  HecN_mem (newGroup X q r) h (fun p e _ hy =>
    New.Hec_away hy (by rintro rfl; exact d e))

lemma Fixed.hecN {L : Level} (h : Fixed L x) (s : ∀ q : Primes, q.val ∣ n → Sph q x) :
    Fixed L (HecN n x) := by
  intro q
  by_cases d : q.val ∣ n
  · exact ((s q d).hecN n).stable _
  exact (h q).HecN_away d

lemma shift_HecN (g : GA)
    (h : ∀ q : Primes, q.val ∣ n → evG q g = 1 ∨ (Sph q x ∧ evG q g ∈ integral q)) :
    g • HecN n x = HecN n (g • x) := by
  induction n using Euler.induction with
  | zero => simp
  | one => simp
  | step q n _ i j =>
    rw [HecN_prime_mul, HecN_prime_mul, smul_sub, ← i (fun p d => h p (dvd_mul_of_dvd_right d _))]
    congr 1
    · rcases h q (dvd_mul_right ..) with e|⟨s,m⟩
      · rw [Hec_shift q e]
      · exact (s.hecN _).shift_hec g m
    · split
      · next e =>
          rw [smul_comm g q.val,
            j e (fun p d => h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _))]
      · rw [smul_zero]

lemma eigen_HecN {R : Type*} [CommRing R] [Module R X] [SMulCommClass GA R X]
    (t : Primes → R) (h : ∀ q : Primes, q.val ∣ n → Hec q x = t q • x) :
    HecN n x = Euler.term t (fun q => q.val) n • x := by
  induction n using Euler.induction with
  | zero => simp
  | one => simp
  | step q n _ i j =>
    rw [HecN_prime_mul, Euler.term_prime_mul,
      i (fun p d => h p (dvd_mul_of_dvd_right d _)), Hec_smul,
      h q (dvd_mul_right ..), ← mul_smul, mul_comm _ (t q), sub_smul]
    split
    · next e =>
        congr 1
        rw [j e (fun p d => h p (dvd_mul_of_dvd_right (d.trans (Nat.div_dvd_of_dvd e)) _)),
          mul_smul,Nat.cast_smul_eq_nsmul]
    · rw [zero_smul]

end OAI.NumberTheory.RankCircuits.XL.Auto
