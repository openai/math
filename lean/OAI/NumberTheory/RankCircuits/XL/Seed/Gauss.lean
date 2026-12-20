module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Hecke
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Ideals

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! The finite Fourier transform of the periodic function. -/

open scoped ComplexConjugate Real nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]


def different (K : Type) [Field K] [NumberField K] : D K :=
  -FI.fac (Zeta.dual 1)

lemma fi_different :
    (different K).fi.val = (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [different,D.fi_neg,D.fi_fac]
  exact (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm

lemma different_nn : 0 ≤ different K := by
  rw [← D.fi_le,D.fi_zero]
  change (different K).fi.val ≤ 1
  rw [fi_different]
  exact FractionalIdeal.coeIdeal_le_one

lemma different_norm : (different K).norm = (NumberField.discr K).natAbs := by
  rw [D.norm,fi_different,FractionalIdeal.coeIdeal_absNorm,absNorm_differentIdeal K]

lemma fi_dual (J : D K) : D.fi (-different K - J) = Zeta.dual J.fi := by
  rw [different,neg_neg,D.fi_sub,D.fi_fac,div_eq_mul_inv,
    ← Zeta.dual_mul,one_mul]

def buzz (x : K) := Complex.exp (2 * π * Complex.I * Algebra.trace ℚ K x)

lemma buzz_add (x y : K) : buzz (x+y) = buzz x * buzz y := by
  rw [buzz,buzz,buzz,map_add,Rat.cast_add,mul_add,Complex.exp_add]

lemma trace_int {x : K} (h : x ∈ D.lat (-different K)) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ K x := by
  unfold D.lat at h
  rw [different,neg_neg,D.fi_fac] at h
  have one : (1 : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
    (FractionalIdeal.mem_one_iff _).mpr ⟨1,map_one _⟩
  obtain ⟨n,e⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
      (I := (1 : FractionalIdeal (𝓞 K)⁰ K)) (by exact (1 : FI K).ne_zero)).mp h 1 one
  exact ⟨n,by simpa [Algebra.traceForm_apply] using e⟩

lemma buzz_unit {x : K} (h : x ∈ D.lat (-different K)) : buzz x = 1 :=
  let ⟨n,e⟩ := trace_int h
  by rw [buzz,← e,Rat.cast_intCast,mul_comm,Complex.exp_int_mul_two_pi_mul_I]

lemma buzz_period {x y : K} (h : x-y ∈ D.lat (-different K)) : buzz x = buzz y :=
  calc _ = buzz ((x-y)+y) := by rw [sub_add_cancel]
       _ = _ := by rw [buzz_add,buzz_unit h,one_mul]

lemma buzz_norm (x : K) : ‖buzz x‖ = 1 := by simp [buzz,Complex.norm_exp,Complex.mul_re]

namespace Hecke

variable (H : Hecke K)

def pad : D K := -different K - H.F

lemma pad_add : H.pad + H.F = -different K := sub_add_cancel ..

def gauss : ℂ :=
  H.cellSum H.pad (fun x ↦ H.paint H.pad x * buzz x)

lemma gauss_period (x y : K) (e : x-y ∈ D.lat (H.pad+H.F)) :
    H.paint H.pad x * buzz x = H.paint H.pad y * buzz y := by
  rw [H.paint_period e, buzz_period (by rwa [H.pad_add] at e)]

lemma gauss_sum {α : Type*} [Fintype α]
    (r : α → K) (ca : Fintype.card α = H.F.size)
    (mem : ∀ i, r i ∈ H.pad.lat)
    (sep : ∀ i j, r i - r j ∈ D.lat (-different K) → i = j) :
    H.gauss = ∑ i, H.paint H.pad (r i) * buzz (r i) :=
  D.sum_rep _ _ (fun x ↦ H.paint H.pad x * buzz x)
    (fun x _ y _ ↦ H.gauss_period x y) r ca mem
    (by rw [H.pad_add]; exact sep)

lemma gauss_unram (u : H.F = 0) : H.gauss = glow (H.χ (different K)) := by
  rw [gauss]
  have e : H.pad = -different K := by rw [pad,u,sub_zero]
  have aux (x : K) (h : x ∈ H.pad.lat) :
      H.paint H.pad x * buzz x = glow (H.χ (different K)) := by
    rw [buzz_unit (e ▸ h), mul_one, H.paint_unram u, e, neg_neg]
  rw [H.cell_congr aux,H.cell_const,u,D.size_zero,Nat.cast_one,one_mul]

variable {I J : D K} {y : K}

def four (J : D K) (y : K) := H.cellSum J (fun x ↦ H.paint J x * buzz (y*x))

lemma four_tight (e : H.pad = I+J) (hy : y ∈ I.lat) (t : Tight H.F.bad I y) :
    H.paint I y * H.four J y = H.gauss := by
  rw [gauss, H.cell_mul e _ (fun x _ z _ ↦ H.gauss_period x z) t hy, four,H.mul_cell]
  apply H.cell_congr
  intro x _
  rw [e,H.paint_mul t,mul_assoc]

lemma lose (hy : y ∈ I.lat) (nt : ¬ Tight H.F.bad I y) :
    ∃ v ∈ H.F.bad, y ∈ D.lat (I+v.atom) := by
  unfold Tight at nt
  push Not at nt
  obtain ⟨v,hv,ne⟩ := nt
  refine ⟨v,hv,V.lat.mpr fun w ↦ ?_⟩
  have h := V.lat.mp hy w
  rw [Finsupp.add_apply,V.atom_apply]
  split
  · subst w
    exact not_not.mp (mt h.at_iff.mpr ne)
  · simpa

lemma four_miss (e : H.pad = I+J) (hy : y ∈ I.lat) (nt : ¬ Tight H.F.bad I y) :
    H.four J y = 0 := by
  obtain ⟨v,hv,hy'⟩ := H.lose hy nt
  obtain ⟨u,t,hu,hu',ne⟩ := H.prim.integral hv
  have p : H.paint 0 u ≠ 1 := by simp [paint,t,ne]
  suffices H.four J y = H.paint 0 u * H.four J y by
    by_contra nz
    exact p (mul_right_cancel₀ nz (by rw [one_mul]; exact this.symm))
  unfold four
  rw [H.mul_cell]
  have eq : I + (J + H.F) = -different K := by rw [← add_assoc,← e,H.pad_add]
  refine (H.cell_mul (show J = (0:D K)+J by simp) _ ?_ t hu).trans ?_
  · intro x _ z _ h
    rw [H.paint_period h]
    have b := D.mul_lat hy h
    rw [eq,mul_sub] at b
    rw [buzz_period b]
  apply H.cell_congr
  intro x hx
  have b := D.mul_lat hy' (D.mul_lat hu' hx)
  rw [show I+v.atom+(H.F-v.atom+J) = -different K by rw [← eq]; abel,
    sub_mul,one_mul,mul_sub] at b
  rw [buzz_period b, ← mul_assoc (H.paint ..), ← H.paint_mul t,zero_add]

lemma four_eq (e : H.pad = I+J) (hy : y ∈ I.lat) :
    H.four J y = H.gauss * conj (H.paint I y) := by
  by_cases t : Tight H.F.bad I y
  · rw [← H.four_tight e hy t, mul_comm (H.paint I y), mul_assoc,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,H.paint_unit t]
    simp
  · rw [H.four_miss e hy t,paint,ite_eq_right t,map_zero,mul_zero]

def cond : ℚ := (different K).norm * H.F.norm

def root : ℂ := H.gauss / Real.sqrt (H.F.norm : ℝ)

lemma cond_pos : 0 < H.cond := mul_pos (D.norm_pos _) (D.norm_pos _)

lemma norm_pad : H.pad.norm = H.cond⁻¹ := by
  rw [pad,D.norm_sub,D.norm_neg,div_eq_mul_inv,cond,mul_inv]

@[simp] lemma root_zero : (0 : Hecke K).root = 1 := by
  simp [root, (0 : Hecke K).gauss_unram rfl]

end Hecke
