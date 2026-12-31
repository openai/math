module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.PairTrace
public import OAI.NumberTheory.Langlands.URep.UDiffBasic
public import OAI.NumberTheory.Langlands.LieAlg.LieTangent
import OAI.NumberTheory.Langlands.MatLie.Banach
public import OAI.Analysis.Langlands.Frobenius

/-!
# Infinitesimal actions of unitary matrices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

attribute [local instance 100] LieRing.ofAssociativeRing
open LieAlg
open scoped Analysis.Langlands.Frobenius

variable {n : ℕ}

abbrev Box (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Real trace. -/
def tau : Box n →ₗ[ℝ] ℝ :=
  Complex.reLm.comp (Matrix.traceLinearMap _ ℝ ℂ)

lemma cyclic : Cyclic (tau (n:=n)) :=
  fun a b => congrArg Complex.re (Matrix.trace_mul_comm a b)

lemma tau_one : tau (1 : Box n) = n := by simp [tau]

lemma tau_star (m : Box n) : tau (m * star m) = ‖m‖^2 := by
  change (m * star m).trace.re = _
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.star_apply,
    show ∀ x : ℂ, star x = starRingEnd ℂ x from fun _ => rfl,Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum,
    Complex.ofReal_re]
  simp only [Matrix.frobenius_norm_def,Real.rpow_two,← Real.sqrt_eq_rpow]
  exact (Real.sq_sqrt (by positivity)).symm

lemma tau_cross (x y : Box n) (hx : star x = -x) (hy : star y = -y) :
    tau (y*y*(x*x)) = ‖x*y‖^2 := by
  rw [← tau_star,star_mul,hx,hy,neg_mul_neg, mul_assoc x, cyclic (x) _, mul_assoc]
  simp only [mul_assoc]

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Representation with specified differential. -/
def Spins (ρ : G →* Box n) (D : LieAlg G →ₗ⁅ℝ⁆ Box n) : Prop :=
  ∀ x, ρ (exp x) = NormedSpace.exp (D x)

variable {ρ : G →* Box n} {D : LieAlg G →ₗ⁅ℝ⁆ Box n}

lemma Spins.deriv (h : Spins ρ D) (x) :
    HasDerivAt (fun t : ℝ => ρ (exp (t • x))) (D x) 0 := by
  simp only [h _,map_smul]
  exact MatLie.hasDerivAt_curve _

lemma Spins.fixed (h : Spins ρ D) (m : Box n) (f : ∀ g, m * ρ g = m) (x) :
    m * D x = 0 :=
  ((h.deriv x).const_mul m).unique (by simp only [f]; exact hasDerivAt_const ..)

variable [IsCompactLie G]

lemma Spins.pre {A : Type} [Group A] [TopologicalSpace A] [IsCompactLie A]
    (h : Spins ρ D) (q : A →ₜ* G) :
    Spins (ρ.comp q.toMonoidHom) (D.comp (LieAlg.map q)) := by
  intro x
  change ρ (q _) = _
  rw [← exp_map,h]
  rfl

variable [ConnectedSpace G]

lemma exp_induction (P : G → Prop) (he : ∀ x, P (exp x))
    (hm : ∀ x y, P x → P y → P (x*y)) (g) : P g := by
  have : g ∈ Subgroup.closure (Set.range exp) := by rw [generated_exp_eq_top]; trivial
  suffices P g ∧ P g⁻¹ from this.1
  induction this using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y,rfl⟩ := hx
    rw [← exp_neg]
    exact ⟨he _,he _⟩
  | one =>
    rw [inv_one,← exp_zero]
    exact ⟨he _,he _⟩
  | mul _ _ _ _ a b =>
    rw [mul_inv_rev]
    exact ⟨hm _ _ a.1 b.1, hm _ _ b.2 a.2⟩
  | inv _ _ a => rw [inv_inv]; exact ⟨a.2,a.1⟩

lemma Spins.commutes (h : Spins ρ D) (m : Box n)
    (f : ∀ x, Commute m (D x)) (g) : Commute m (ρ g) := by
  refine exp_induction (fun g => Commute m (ρ g)) (fun x => ?_) (fun x y a b => ?_) g
  · rw [h]
    exact (f x).exp_right
  · rw [map_mul]
    exact a.mul_right b

lemma Spins.fixes (h : Spins ρ D) (m : Box n) (f : ∀ x, m * D x = 0)
    (g) : m * (ρ g - 1) = 0 := by
  rw [mul_sub,mul_one,sub_eq_zero]
  refine exp_induction (fun g => m * ρ g = m) (fun x => ?_) (fun x y a b => ?_) g
  · have k : SemiconjBy m (D x) 0 := by rw [SemiconjBy,f,zero_mul]
    rw [h,k.exp_right.eq, NormedSpace.exp_zero,one_mul]
  · rw [map_mul,← mul_assoc,a,b]

lemma Spins.fixes_left (h : Spins ρ D) (m : Box n) (f : ∀ x, D x * m = 0)
    (g) : (ρ g - 1) * m = 0 := by
  rw [sub_mul,one_mul,sub_eq_zero]
  refine exp_induction (fun g => ρ g * m = m) (fun x => ?_) (fun x y a b => ?_) g
  · have k : SemiconjBy m 0 (D x) := by rw [SemiconjBy,f,mul_zero]
    rw [h, ← k.exp_right.eq, NormedSpace.exp_zero,mul_one]
  · rw [map_mul,mul_assoc,b,a]

lemma Spins.cross {A : Type} [Group A] [TopologicalSpace A] [IsCompactLie A]
    [ConnectedSpace A] {σ : A →* Box n} {E : LieAlg A →ₗ⁅ℝ⁆ Box n}
    (h : Spins ρ D) (k : Spins σ E)
    {g a} (f : (ρ g - 1)*(σ a - 1) ≠ 0) :
    ∃ x y, D x * E y ≠ 0 := by
  by_contra! z
  exact f (h.fixes_left _ (fun x => k.fixes _ (z x) a) g)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
