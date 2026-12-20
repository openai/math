module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Weave

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal Matrix
variable {p q : Nat.Primes}
variable {A : Mat ℤ_[p]}

/-- A matrix with determinant q (distinct from p). -/
structure Probe (q : Nat.Primes) (A : Mat ℤ_[p]) : Prop where
  ne : q ≠ p
  det : A.det = q.val

lemma cayley (A : Mat ℤ_[p]) (v : Lane p) :
    A *ᵥ (A *ᵥ v) - A.trace • (A *ᵥ v) + A.det • v = 0 := by
  rw [trace_fin_two,det_fin_two]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

namespace Probe

lemma unit (h : Probe q A) : IsUnit A := by
  rw [isUnit_iff_isUnit_det,h.det]
  exact Auto.padic_isUnit_prime h.ne.symm

lemma output_ne (h : Probe q A) {v : Lane p} (hv : v ≠ 0) : A *ᵥ v ≠ 0 :=
  fun he => hv (mulVec_injective_of_isUnit h.unit (he.trans (mulVec_zero _).symm))

lemma trace (h : Probe q A) {v : Lane p} (hv : v ≠ 0) {a : ℤ_[p]}
    (he : A *ᵥ (A *ᵥ v) - a • (A *ᵥ v) + (q.val : ℤ_[p]) • v = 0) :
    A.trace = a := by
  have hc := cayley A v
  rw [h.det] at hc
  exact smul_left_injective _ (h.output_ne hv)
    (sub_right_injective (add_right_cancel (hc.trans he.symm)))

lemma not_involution (h : Probe q A) : ∃ v, A *ᵥ (A *ᵥ v) ≠ v := by
  by_contra! he
  have ee : A*A = 1 :=
    ext_of_mulVec_single (fun _ => by rw [← mulVec_mulVec,he,one_mulVec])
  have ed := congrArg Matrix.det ee
  rw [det_mul,h.det,det_one] at ed
  have : q.val * q.val = 1 := by exact_mod_cast ed
  nlinarith [q.prop.one_lt]

lemma mult_trace (h : Probe q A) {e : ℤ_[p]} (hs : e*e = 1)
    {v : Lane p} (hv : v ≠ 0) (he : A *ᵥ v = (q.val * e) • v) :
    A.trace = (q.val + 1 : ℤ_[p]) * e := by
  apply h.trace hv
  rw [he,mulVec_smul,he,smul_smul,smul_smul,← sub_smul,← add_smul]
  apply smul_eq_zero.mpr
  left
  linear_combination -(q.val : ℤ_[p])*hs

lemma not_scalar (h : Probe q A) {e : ℤ_[p]} (hs : e*e = 1) :
    ¬∀ v, A *ᵥ v = (q.val * e) • v := by
  intro he
  have ea : A = (q.val * e) • (1 : Mat ℤ_[p]) :=
    ext_of_mulVec_single (fun _ => by rw [he,smul_mulVec,one_mulVec])
  have ed := congrArg Matrix.det ea
  rw [h.det,det_smul,Fintype.card_fin,det_one,mul_one,mul_pow,sq e,hs,mul_one] at ed
  have : q.val = q.val ^ 2 := by exact_mod_cast ed
  nlinarith [q.prop.one_lt]

end Probe

lemma finite_thread_zero {G : Type*} [AddCommGroup G] (p : Nat.Primes) (x : ℕ → G)
    (hk : ∀ k, (p.val^k : ℕ) • x k = 0)
    (hc : ∀ k j, x k = (p.val^j : ℕ) • x (k+j))
    (hf : (Set.range x).Finite) (k : ℕ) : x k = 0 := by
  classical
  let pick (y : G) := Function.invFun x y
  obtain ⟨j,hj⟩ := (hf.image pick).exists_le
  let n := pick (x (k+j))
  have hx : x n = x (k+j) := Function.apply_invFun_apply
  have hn : n ≤ j := hj _ ⟨_,⟨_,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := pow_dvd_pow p.val hn
  rw [hc k j, ← hx, hr,mul_comm,mul_smul,hk,smul_zero]

lemma Mesh.finite_thread_zero {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (m : Mesh p G) (f : G →+ H) (v : Lane p)
    (hf : (Set.range (fun k => f (m.node k v))).Finite) (k) :
    f (m.node k v) = 0 :=
  Reef.finite_thread_zero p (fun k => f (m.node k v))
    (fun _ => by rw [← map_nsmul,m.kill,map_zero])
    (fun i j => by rw [m.compat_pow i j,map_nsmul]) hf k

end OAI.NumberTheory.RankCircuits.XL.Reef
