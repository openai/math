module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Motion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

namespace Still

section

variable {K : Type*} [Field K]

def Scalar (A : Mat K) : Prop := ∃ c : K, A = c • 1

lemma scalar_one : Scalar (1 : Mat K) := ⟨1,(one_smul _ _).symm⟩

lemma Scalar.mul {A B : Mat K} (ha : Scalar A) (hb : Scalar B) : Scalar (A*B) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a*b, by rw [smul_mul_assoc, one_mul, smul_smul]⟩

def cut (A : Mat K) : Mat K := A - (A.trace/2) • 1

lemma trace_cut (h : (2 : K) ≠ 0) (A : Mat K) : (cut A).trace = 0 := by
  rw [cut, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Nat.cast_ofNat, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

lemma cut_ne {A : Mat K} (h : ¬Scalar A) : cut A ≠ 0 := fun e => h ⟨_, sub_eq_zero.mp e⟩

lemma commute_cut (A : Mat K) : A * cut A = cut A * A := by
  rw [cut, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

lemma dual (h : (2 : K) ≠ 0) {A : Mat K} (ha : ¬Scalar A) :
    ∃ B : Mat K, B.trace = 0 ∧ (B*A).trace = 1 := by
  obtain ⟨i,j,e⟩ : ∃ i j, cut A i j ≠ 0 := by
    by_contra! hh
    exact cut_ne ha (Matrix.ext hh)
  let B := Matrix.single j i (cut A i j)⁻¹
  refine ⟨cut B, trace_cut h _, ?_⟩
  calc
    _ = (B * cut A).trace := by
      rw [cut, cut, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by rw [Matrix.trace_single_mul, smul_eq_mul, inv_mul_cancel₀ e]

lemma triple {X Y : Mat K} (hx : X.trace = 0) (hy : Y.trace = 0) (A : Mat K) :
    X*Y*A - A*(X*Y) = (Y*A).trace • X - (X*A).trace • Y := by
  have x : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right (by rwa [Matrix.trace_fin_two] at hx)
  have y : Y 1 1 = -Y 0 0 := eq_neg_of_add_eq_zero_right (by rwa [Matrix.trace_fin_two] at hy)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, x, y] <;> ring

end

variable {p : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G]
  {χ : G →* ℤ_[p]ˣ} {r : Resid χ} {d : G → Mat (ZMod p)}

/-- A jet with vanishing trace at an element with nonscalar image
is a conjugation perturbation there. -/
lemma regular (h : (2 : ZMod p) ≠ 0) (hd : r.Jet d)
    {g} (hg : ¬Scalar (r.rho g)) (ht : (d g).trace = 0) :
    ∃ x, r.swing x g = d g := by
  obtain ⟨B, tr, pair⟩ := dual h hg
  have e := triple (sl_trace (hd.coc g)) tr (r.rho g)
  rw [pair, hd.coc_mul_rho, ht, one_smul, zero_smul, sub_zero] at e
  obtain ⟨x, hx⟩ := r.motion_swing h ((hd.coc g).val * B * r.rho g)
  exact ⟨x, by
    rw [hx, r.motion_apply, ← mul_assoc (r.rho g), ← sub_mul, e, hd.coc_mul_rho]⟩

end Still

end OAI.NumberTheory.RankCircuits.XL.Gal
