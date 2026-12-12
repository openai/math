module

public import OAI.NumberTheory.Transcendence.Modularity.Delta
public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthSeries
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Extension.Linear

/-! # Diamond jets of the patched trace

Over a power series ring, in mixed-characteristic jets (assigning
degree one both to variables and to a fixed prime power),
realize the diamond algebra by generator ↦ 1 + variable.

Includes triangular coefficient matrices arising by combining with a
tester family. For individual-variable jet rings/truncated coordinate
extraction compare `OAI/Computability/BorderVNP/ResidueJetRing`; here
we need the mixed-characteristic cut.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open MvPowerSeries

variable {O J : Type*} [CommRing O] [Fintype J] {p : Nat.Primes}
variable {b k u : ℕ}

private theorem principal_pow_step {R : Type*} [CommRing R] (I : Ideal R)
    {q : ℕ} (hq : (q : R) ∈ I) {x : R} (hx : x - 1 ∈ I) :
    ∀ m : ℕ, x ^ (q^m) - 1 ∈ I^(m+1) := by
  have hx' : Ideal.Quotient.mk I x = 1 := by
    simpa [sub_eq_zero] using (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  intro m
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ q, pow_mul, ← mul_geom_sum]
    rw [pow_succ I]
    apply Ideal.mul_mem_mul ih
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [hx'] using Ideal.Quotient.eq_zero_iff_mem.mpr hq

/-- Realize diamonds by jets when the p-power quotient is sufficiently deep. -/
theorem jet_exists (hu : b*k ≤ u)
    (I : Ideal O) (hp : (p.val : O)^b ∈ I) :
    ∃ f : Lambda p u J O →ₐ[O] Jet J I k,
      ∀ j : J, f (Lambda.diamond O (Delta.gen j)) = Ideal.Quotient.mk _ (1 + X j) := by
  let x (j : J) : Jet J I k := Ideal.Quotient.mk _ (1 + X j)
  have pow (j : J) : x j ^ (p.val ^ u) = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one]
    apply dvd_trans _ (pow_dvd_pow p.val hu)
    rw [orderOf_dvd_iff_pow_eq_one]
    rw [pow_mul]
    dsimp only [x]
    rw [← map_pow, ← map_one (Ideal.Quotient.mk _), ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_le_pow_right (Nat.le_succ k)
    apply principal_pow_step
    · simpa using hp
    · simp
  refine ⟨Lambda.eval (Delta.lift x pow), fun j => ?_⟩
  rw [Lambda.eval_diamond, Delta.lift_gen]

section

variable {I : Ideal O} {f : Lambda p u J O →ₐ[O] Jet J I k}
variable (hf : ∀ j : J, f (Lambda.diamond O (Delta.gen j)) = Ideal.Quotient.mk _ (1 + X j))
include hf

theorem exists_lift_jet (h : Lambda p u J O) :
    ∃ z : MvPowerSeries J O, constantCoeff z = Lambda.aug h ∧ Ideal.Quotient.mk _ z = f h := by
  induction h using Lambda.induction_on with
  | diamond g =>
    rw [← Delta.prod_gen_pow g, Lambda.aug_diamond]
    refine ⟨∏ j, (1 + X j)^(g.val j), by simp, ?_⟩
    simp_rw [map_prod, map_pow, hf]
  | add x y hx hy =>
    obtain ⟨a,h₁,h₂⟩ := hx
    obtain ⟨b,h₃,h₄⟩ := hy
    exact ⟨a+b, by rw [map_add,h₁,h₃,map_add], by rw [map_add,h₂,h₄,map_add]⟩
  | smul c x hx =>
    obtain ⟨a,h₁,h₂⟩ := hx
    refine ⟨algebraMap O _ c * a, ?_, ?_⟩
    · rw [map_mul, h₁,map_smul,smul_eq_mul]; rfl
    · rw [map_mul,h₂,map_smul,Algebra.smul_def]
      rfl

theorem jet_zero (hp : (p.val : O)^b ∈ I) :
    Lambda.ideal b ^ k ≤ RingHom.ker f := by
  let D := I.comap (constantCoeff (σ := J))
  let π := Ideal.Quotient.mk (D ^ k)
  have h : Lambda.ideal b ≤ (D.map π).comap f := by
    intro g hg
    obtain ⟨z,h₁,h₂⟩ := exists_lift_jet hf g
    rw [Ideal.mem_comap, ← h₂]
    apply Ideal.mem_map_of_mem
    rw [Ideal.mem_comap,h₁]
    exact I.mem_of_dvd (Lambda.mem_ideal.mp hg) hp
  have hp' : (D.map π)^k = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact (Ideal.mk_ker ..).ge
  refine ((Ideal.pow_right_mono h k).trans (Ideal.le_comap_pow _ _)).trans ?_
  rw [hp']
  exact le_rfl


omit [Fintype J] in
theorem exists_monomial (a : J →₀ ℕ) :
    ∃ h, f h = Ideal.Quotient.mk _ (monomial a 1) := by
  refine ⟨∏ j ∈ a.support, (Lambda.diamond O (Delta.gen j) - 1)^(a j), ?_⟩
  rw [monomial_eq', map_one, one_mul]
  simp [Finsupp.prod, hf]

end

/-- Determinant of the triangular jet matrix, given characteristic-zero
lifts with prescribed constant coefficients. -/
theorem det_expansion [DecidableEq J] (n : ℕ)
    {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A O) (z : A → A → MvPowerSeries J O)
    (hz : ∀ i j, constantCoeff (z i j) = M i j) :
    (Matrix.of fun (x y : A × (J → Fin n)) =>
      coeff (multi x.2) (monomial (multi y.2) 1 * z x.1 y.1)).det
      = M.det ^ (n ^ Fintype.card J) := by
  let B := J → Fin n
  let φ (x : A × B) := OrderDual.toDual (toLinearExtension x.2)
  let E := Matrix.of fun (x y : A × B) =>
    coeff (multi x.2) (monomial (multi y.2) 1 * z x.1 y.1)
  let D := Matrix.blockDiagonal (fun _ : B => M)
  have hE : E.BlockTriangular φ := by
    intro x y h
    unfold E
    rw [Matrix.of_apply, coeff_monomial_mul, ite_eq_right]
    exact fun hy => h.not_ge (toLinearExtension.monotone (multi_le.mp hy))
  have hD : D.BlockTriangular φ := by
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    exact Matrix.blockDiagonal_apply_ne _ _ _ (by rintro rfl; exact h.false)
  have he (a) : E.toSquareBlock φ a = D.toSquareBlock φ a := by
    ext ⟨⟨i,b⟩,hb⟩ ⟨⟨j,c⟩,hc⟩
    have eq : b = c := hb.trans hc.symm
    change E (i,b) (j,c) = D (i,b) (j,c)
    unfold E D
    rw [eq, Matrix.of_apply, Matrix.blockDiagonal_apply_eq,
      coeff_monomial_mul, ite_eq_left le_rfl, one_mul, tsub_self,
      coeff_zero_eq_constantCoeff, hz]
  have e : E.det = D.det := by
    rw [hE.det, hD.det]
    simp only [he]
  rw [Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin] at e
  exact e

variable {T M : Type*}

abbrev g (j : J) : Lambda p u J O := Lambda.diamond O (Delta.gen j)

@[elab_as_elim]
theorem lambda_induction {P : Lambda p u J O → Prop} (h : Lambda p u J O)
    (one : P 1)
    (mul : ∀ x (j : J), P x → P (x * g j))
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (c : O) x, P x → P (c • x)) : P h := by
  refine Lambda.induction_on h (fun d => ?_) add smul
  let S : Submonoid (Lambda p u J O) := {
    carrier := {a | ∀ x, P x → P (x*a)}
    one_mem' := fun x => by rw [mul_one]; exact id
    mul_mem' := fun {a b} ha hb x hx => by rw [← mul_assoc]; exact hb _ (ha _ hx) }
  have hd : Lambda.diamond O d ∈ S := by
    rw [← Delta.prod_gen_pow d, map_prod]
    refine prod_mem fun j _ => ?_
    rw [map_pow]
    exact pow_mem (show g j ∈ S from fun x => mul x j) _
  simpa using hd 1 one

/-- If `τ` satisfies a quadratic recurrence under diamond-generator shifts,
all Λ-shifts lie in the O-span of squarefree shifts. -/
theorem mem_of_recurrence
    [AddCommGroup M] [Module O M] [Module (Lambda p u J O) M]
    [IsScalarTower O (Lambda p u J O) M] (τ : T → M)
    (hr : ∀ (j : J) t, ∃ x y, let γ : Lambda p u J O := g j; γ^2 • τ t = γ • τ x + τ y)
    (W : Submodule O M)
    (hW : ∀ (s : Finset J) t, (∏ j ∈ s, (g j : Lambda p u J O)) • τ t ∈ W)
    (h : Lambda p u J O) (t : T) :
    h • τ t ∈ W := by
  classical
  suffices ∀ (s : Finset J) t', (h * ∏ j ∈ s, g j) • τ t' ∈ W by
    simpa using this ∅ t
  induction h using lambda_induction with
  | one => simpa using hW
  | mul a j ha =>
    intro s t'
    rw [mul_assoc]
    by_cases hj : j ∈ s
    · obtain ⟨x,y,eq⟩ := hr j t'
      rw [← Finset.prod_erase_mul _ _ hj, mul_left_comm (g j), ← sq, ← mul_assoc,
        mul_smul, eq, smul_add, ← mul_smul, mul_assoc, Finset.prod_erase_mul _ _ hj]
      exact W.add_mem (ha s x) (ha _ y)
    · rw [← Finset.prod_insert hj]
      exact ha _ _
  | add a b ha hb =>
    intro s t'
    rw [add_mul, add_smul]
    exact W.add_mem (ha s t') (hb s t')
  | smul c a ha =>
    intro s t'
    rw [smul_mul_assoc, smul_assoc]
    exact W.smul_mem _ (ha s t')

variable [CommRing T] [Algebra O T]

/-- Matrix growth: from an augmented minor, obtain a large determinant
in the image (mod `L`) of copies of `T / K`. -/
theorem jet_matrix [DecidableEq J]
    {A : Type*} [Fintype A] [DecidableEq A]
    {n : ℕ} (hu : b*k ≤ u)
    (I L : Ideal O) (hp : (p.val : O)^b ∈ I)
    (hL : I ^ (k - Fintype.card J * n) ≤ L)
    (K : Ideal T) (τ : T →ₗ[O] (A → Lambda p u J O))
    (hz : ∀ t ∈ K, ∀ i, τ t i ∈ Lambda.ideal b ^ k)
    (hr : ∀ (j : J) t, ∃ x y, ∀ i, g j ^ 2 * τ t i = g j * τ x i + τ y i)
    (t : A → T) :
    let D := A × (J → Fin n)
    ∃ (N : Matrix D D O) (F : (Finset J → T ⧸ K) →ₗ[O] (D → O ⧸ L)),
      N.det = (Matrix.of fun i j => Lambda.aug (τ (t j) i)).det ^ (n ^ Fintype.card J) ∧
      ∀ j, (fun i => Ideal.Quotient.mk _ (N i j)) ∈ LinearMap.range F := by
  intro D
  obtain ⟨f,hf⟩ := jet_exists (J := J) hu I hp
  choose z h₁ h₂ using (fun i j => exists_lift_jet hf (τ (t j) i))
  let read : (A → Lambda p u J O) →ₗ[O] (D → O ⧸ L) :=
    LinearMap.pi fun i =>
      LinearMap.proj i.2 ∘ₗ box n I L hL ∘ₗ f.toLinearMap ∘ₗ LinearMap.proj i.1
  let col (h : Lambda p u J O) : (T ⧸ K) →ₗ[O] (D → O ⧸ L) :=
    linLift K (read ∘ₗ (h • τ)) (by
      intro x hx
      funext i
      change box n I L hL (f (h * τ x i.1)) i.2 = 0
      rw [map_mul, RingHom.mem_ker.mp (jet_zero hf hp (hz x hx i.1)), mul_zero, map_zero]
      rfl)
  let F := LinearMap.lsum O _ O (fun s => col (∏ j ∈ s, g j))
  refine ⟨_, F, det_expansion n _ z h₁, ?_⟩
  rintro ⟨j,a⟩
  obtain ⟨h,hh⟩ := exists_monomial hf (multi a)
  suffices read (h • τ (t j)) ∈ LinearMap.range F by
    refine Eq.mpr (congrArg (· ∈ LinearMap.range F) ?_) this
    funext i
    change _ = box n I L hL (f (h * τ (t j) i.1)) i.2
    rw [map_mul, hh, ← h₂, ← map_mul, box_apply]
    rfl
  refine mem_of_recurrence τ ?_ ((LinearMap.range F).comap read) ?_ h (t j)
  · intro j' x
    obtain ⟨y,z',e⟩ := hr j' x
    exact ⟨y,z',funext e⟩
  · intro s x
    refine ⟨Pi.single s (Ideal.Quotient.mk _ x), ?_⟩
    unfold F
    rw [LinearMap.lsum_piSingle]
    rfl

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
