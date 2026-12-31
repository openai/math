module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Movement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Orbit

/-!
# Moving a polynomial kernel

Take a polynomial matrix such that the Taylor product through N is
regular even inserting variables with simple poles. Here we construct
the regularized motion on the band and specialize it formally.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Sen.CC Finset

variable [Theory] {p : ℕ} [Fact p.Prime] {b : Band p}
  {d : Type} [Fintype d] [DecidableEq d]

structure Kernel (F : Frame b d) (w : Grade) (N : ℕ) where
  M : ℕ → Matrix d d (Plus p)
  eig (k i j) : Eig w (M k i j)
  splits (i : Fin w.h) (k : ℕ) (hk : k ≤ N) :
    Splits (t p (Cp p) b.I ^ k) (∑ j ∈ range (k+1),
      (sheet b.I i).mapMatrix (M (k-j)) * F.U j)

namespace Kernel

open ArithmeticGeometry.Langlands

variable {F : Frame b d} {w : Grade} {N : ℕ} (K : Kernel F w N)

def H (i : Fin w.h) (k : ℕ) : Matrix d d b.R :=
  (sheet b.I i).mapMatrix (K.M k)

variable (ρ : Gp p →* Matrix d d ℚ_[p]) in
def target (g : Gp p) : Matrix d d (Plus p) :=
  (∑ k ∈ range (N+1), param g ^ k • K.M k) * (ρ g).map (algebraMap _ _)

local notation "t₀" => t p (Cp p) b.I

variable (i : Fin w.h)

def reg (k : ℕ) : Matrix d d b.R :=
  if h : k ≤ N then Matrix.of (fun a j => (K.splits i k h a j).choose)
  else 0

lemma reg_spec (k : ℕ) (hk : k ≤ N) :
    t₀ ^ k • K.reg i k = ∑ j ∈ range (k+1), K.H i j * F.U (k-j) := by
  calc
    _ = ∑ j ∈ range (k+1), K.H i (k-j) * F.U j := by
      rw [reg, dite_eq_left hk]
      exact Matrix.ext fun a j => (K.splits i k hk a j).choose_spec.symm
    _ = _ := by
      rw [← sum_range_reflect]
      apply sum_congr rfl
      intro j hj
      rw [mem_range] at hj
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega : j ≤ k)]

def z (ψ : Twist p) : Matrix d d b.R :=
  (∑ k ∈ range (N+1), ψ.delta b.I ^ k • K.reg i k) * F.Binv.map (ψ.map b.I)

lemma specialize {S : Type} [CommRing S] [Algebra ℚ_[p] S]
    (τ : b.R →ₐ[ℚ_[p]] S) (ψ : Twist p) (X : S) (he : τ (ψ.delta b.I) = X * τ t₀) :
    τ.mapMatrix (K.z i ψ) =
      ∑ k ∈ range (N+1), X^k • (τ.mapMatrix (K.H i k) *
        ∑ j ∈ range (N+1-k), X^j • τ.mapMatrix (F.transport ψ j)) := by
  simp only [mul_sum, smul_sum]
  rw [← sum_range_diag_flip (N+1) (fun k j =>
    X^k • (τ.mapMatrix (K.H i k) * (X^j • τ.mapMatrix (F.transport ψ j))))]
  rw [z, map_mul, map_sum, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rw [mapMatrix_smul, map_pow, he, mul_pow, ← map_pow, mul_smul, ← mapMatrix_smul,
    K.reg_spec i k (by omega), map_sum, smul_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Frame.transport, map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← pow_add, Nat.add_sub_of_le (by omega : j ≤ k), mul_assoc]

variable {ρ : Gp p →* Matrix d d ℚ_[p]}

open scoped Analysis.Langlands.MNA

lemma contact_sum {ι : Type} (s : Finset ι) (f : ι → Twist p → b.R)
    (h : ∀ j ∈ s, Contact (f j)) :
    Contact (fun ψ => ∑ j ∈ s, f j ψ) := by
  simp_rw [← Finset.sum_apply]
  exact (contactRing b).sum_mem h

lemma contact [Adic.AxTransport] (hm : Matching ρ F)
    (hc : Continuous ρ) (hb : ∀ g, ‖ρ g‖ ≤ 1) (a j : d) :
    Contact (fun ψ => K.z i ψ a j) := by
  simp only [z, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply]
  refine contact_sum _ (fun l ψ => _) fun l _ =>
    Contact.mul ?_ (contact_Binv hm hc hb l j)
  refine contact_sum _ (fun k ψ => _) fun k _ =>
    Contact.mul ?_ (contact_const _)
  exact (contactRing b).pow_mem
    (show Contact (fun ψ => ψ.delta b.I) from (contact_t hc hb).sub (contact_const _)) k

lemma eig_target (g : Gp p) (a j : d) :
    Eig w (K.target ρ g a j) := by
  simp only [target, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply]
  apply Eig.sum
  intro l _
  rw [mul_comm, ← Algebra.smul_def]
  exact (Eig.sum _ _ (fun k _ => (K.eig k _ _).smul _)).smul _

end Kernel

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
