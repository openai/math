module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Character approximation on a box

An elementary moment identity supplies the circle-valued test in
the masked-reading argument of P7 LT:thm:pole-detection (also used
for the powered-row variant). The box need not have equal sides.
This is a slight change in choosing the additive character: we
approximate a prescribed additive function throughout an inner
box, not just ask for concentration and spread.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open scoped ComplexConjugate

open scoped Real

private def phase : AddChar UnitAddCircle ℂ :=
  ⟨fun t => (AddCircle.toCircle t : ℂ),
    by simp [AddCircle.toCircle_zero], by simp [AddCircle.toCircle_add]⟩

private lemma chord (t : UnitAddCircle) : 4*‖t‖ ≤ ‖phase t - 1‖ := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, |x| ≤ 1/2 ∧ (x : UnitAddCircle) = t := by
    refine ⟨AddCircle.equivIoc 1 (-1/2) t, ?_, AddCircle.coe_equivIoc⟩
    have h := (AddCircle.equivIoc 1 (-1/2) t).property
    rw [Set.mem_Ioc] at h
    rw [abs_le]
    constructor <;> linarith
  change _ ≤ ‖((AddCircle.toCircle (x : UnitAddCircle)) : ℂ) - 1‖
  rw [(AddCircle.norm_coe_eq_abs_iff 1 (x := x) one_ne_zero).mpr (by simpa using hx),
    AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * π * x / 2 = π * x by ring, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
  have h := Real.mul_abs_le_abs_sin (x := π*x) (by
    rw [abs_mul, abs_of_pos Real.pi_pos, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hx Real.pi_pos.le)
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] at h
  linarith

private lemma phase_norm (t) : ‖phase t‖ = 1 := Circle.norm_coe _

section
variable {G : Type} [AddCommGroup G] [Fintype G]

private lemma lift_phase (ψ : AddChar G ℂ) :
    ∃ χ : G →+ UnitAddCircle, ∀ g, phase (χ g) = ψ g := by
  let e := AddCircle.homeomorphCircle (T := 1) one_ne_zero
  have eq (t) : phase t = (e t : ℂ) := by
    dsimp only [e]; rw [AddCircle.homeomorphCircle_apply]; rfl
  have inj : Function.Injective phase := by
    intro x y h; rw [eq,eq] at h; exact e.injective (Circle.ext h)
  have ex (g) : ∃ t, phase t = ψ g := by
    let c : Circle := ⟨ψ g, mem_sphere_zero_iff_norm.mpr (ψ.norm_apply g)⟩
    refine ⟨e.symm c, ?_⟩
    rw [eq]
    exact congrArg (fun c : Circle => (c : ℂ)) (e.apply_symm_apply c)
  choose f hf using ex
  refine ⟨⟨⟨f, inj ?_⟩, fun x y => inj ?_⟩, hf⟩
  · rw [hf, ψ.map_zero_eq_one, phase.map_zero_eq_one]
  · rw [hf, ψ.map_add_eq_mul, phase.map_add_eq_mul,hf,hf]

section

variable {V : Type} [AddCommGroup V]

/-- Reproduction on a finite list via orthogonality. -/
private lemma reproduce {A : Type} [Fintype A] [DecidableEq A]
    (e : AddChar G ℂ → AddChar V ℂ)
    (v : A → V)
    (orth : ∀ a b, ∑ ψ, e ψ (v a) * conj (e ψ (v b)) =
      if a = b then (Fintype.card G : ℂ) else 0)
    (a : A) :
    ∑ ψ, e ψ (v a) * conj (∑ b, e ψ (v b)) = (Fintype.card G : ℂ) := by
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [orth]

private lemma large_coeff {A B : Type}
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : AddChar G ℂ → AddChar V ℂ)
    (v : A → V) (w : B → V)
    (orth : ∀ a b, ∑ ψ, e ψ (v a) * conj (e ψ (v b)) =
      if a = b then (Fintype.card G : ℂ) else 0)
    (orth' : ∀ a b, ∑ ψ, e ψ (w a) * conj (e ψ (w b)) =
      if a = b then (Fintype.card G : ℂ) else 0)
    (sum : ∀ a b, ∃ c, v a + v b = w c) :
    ∃ ψ, (Fintype.card A : ℝ) ≤ ‖∑ b, e ψ (w b)‖ := by
  let S ψ := ∑ a, e ψ (v a)
  let T ψ := ∑ b, e ψ (w b)
  have sq : ∑ ψ, S ψ * conj (S ψ) = (Fintype.card A : ℂ)*Fintype.card G := by
    conv => lhs; arg 2; ext ψ; lhs; unfold S
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]; unfold S
    simp only [reproduce e v orth]; simp
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at sq
  have sq' : ∑ ψ, ‖S ψ‖^2 = (Fintype.card A : ℝ)*Fintype.card G := by exact_mod_cast sq
  have triple (a b) :
      ∑ ψ, e ψ (v a) * e ψ (v b) * conj (T ψ) = (Fintype.card G : ℂ) := by
    obtain ⟨c,h⟩ := sum a b
    simp only [← AddChar.map_add_eq_mul,h]
    exact reproduce e w orth' c
  have cub : ∑ ψ, S ψ * S ψ * conj (T ψ) =
      ((Fintype.card A : ℂ)*Fintype.card G)*Fintype.card A := by
    simp only [S,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    conv => lhs; arg 2; ext a; rw [Finset.sum_comm]
    simp only [triple, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  obtain ⟨ψ₀,_,hm⟩ := Finset.univ.exists_max_image (fun ψ => ‖T ψ‖) Finset.univ_nonempty
  refine ⟨ψ₀, (mul_le_mul_iff_right₀
    (show 0 < (Fintype.card A : ℝ)*Fintype.card G by positivity)).mp ?_⟩
  calc
    _ = ‖∑ ψ, S ψ * S ψ * conj (T ψ)‖ := by simp [cub]
    _ ≤ ∑ ψ, ‖S ψ * S ψ * conj (T ψ)‖ := norm_sum_le _ _
    _ ≤ ∑ ψ, ‖S ψ‖^2 * ‖T ψ₀‖ := by
      refine Finset.sum_le_sum fun ψ hp => ?_
      rw [norm_mul,norm_mul, ← pow_two, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hm ψ hp) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,sq']

private lemma prescribed {A B : Type} [Fintype A] [Nonempty A] [Fintype B]
    (L : V →+ G) (Q : V →+ UnitAddCircle)
    (v : A → V) (w : B → V)
    (hv : Function.Injective (L ∘ v)) (hw : Function.Injective (L ∘ w))
    (sum : ∀ a b, ∃ c, v a + v b = w c) :
    ∃ χ : G →+ UnitAddCircle, (Fintype.card A : ℝ) ≤
      ‖∑ b, phase (χ (L (w b)) - Q (w b))‖ := by
  classical
  choose χ hχ using (lift_phase (G := G))
  let e ψ := phase.compAddMonoidHom ((χ ψ).comp L - Q)
  have orth {I : Type} [DecidableEq I] (f : I → V) (hf : Function.Injective (L ∘ f))
      (a b : I) :
      ∑ ψ, e ψ (f a) * conj (e ψ (f b)) =
        if a = b then (Fintype.card G : ℂ) else 0 := by
    split_ifs with hab
    · subst b
      have k ψ : ‖e ψ (f a)‖ = 1 := phase_norm _
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, k]
    · let q i := phase (-Q (f i))
      have eq ψ i : e ψ (f i) = ψ (L (f i))*q i := by
        change phase (χ ψ (L (f i)) - Q (f i)) = _
        rw [sub_eq_add_neg, phase.map_add_eq_mul, hχ]
      have k ψ : e ψ (f a) * conj (e ψ (f b)) =
          ψ (L (f a) + -L (f b)) * (q a * conj (q b)) := by
        rw [eq,eq,map_mul,ψ.map_add_eq_mul,ψ.map_neg_eq_conj]
        ring
      have ne : L (f a) + -L (f b) ≠ 0 :=
        by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (fun h => hab (hf h))
      simp only [k]
      rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite,ite_eq_right ne,zero_mul]
  obtain ⟨ψ,h⟩ := large_coeff e v w (orth _ hv) (orth _ hw) sum
  exact ⟨χ ψ,h⟩

end
end

variable {ι : Type} [Fintype ι]

private def vector {N : ι → ℕ} (a : (i : ι) → Fin (N i)) : ι → ℤ :=
  fun i => (a i : ℕ)

omit [Fintype ι] in
private lemma phase_sum (s : Finset ι) (f : ι → UnitAddCircle) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, phase.map_add_eq_mul,ih]

private def dirichlet (t : UnitAddCircle) (m : ℕ) : ℂ :=
  ∑ j : Fin m, phase t ^ (j : ℕ)

private lemma dirichlet_le (t : UnitAddCircle) (m : ℕ) :
    ‖dirichlet t m‖ ≤ m := by
  unfold dirichlet
  apply (norm_sum_le _ _).trans
  simp [norm_pow,phase_norm]

private lemma dirichlet_wt (t : UnitAddCircle) (m : ℕ) :
    ‖t‖ * ‖dirichlet t m‖ ≤ 1 := by
  have h : ‖dirichlet t m‖ * ‖phase t - 1‖ ≤ 2 := by
    rw [← norm_mul, dirichlet, Fin.sum_univ_eq_sum_range (fun j => phase t ^ j), geom_sum_mul]
    exact (norm_sub_le ..).trans (by rw [norm_pow,phase_norm,one_pow,norm_one]; norm_num)
  linarith [mul_le_mul_of_nonneg_left (chord t) (norm_nonneg (dirichlet t m))]

private lemma vector_sum [DecidableEq ι] (F : (ι → ℤ) →+ UnitAddCircle) (N : ι → ℕ) :
    ∑ a : (i : ι) → Fin (N i), phase (F (vector a)) =
      ∏ i, dirichlet (F (Pi.single i 1)) (N i) := by
  unfold dirichlet
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq : vector a = ∑ i, (a i : ℕ) • (Pi.single i 1 : ι → ℤ) := by
    ext i; simp [vector, Finset.sum_apply,Pi.single_apply]
  rw [eq,map_sum,phase_sum]
  simp only [map_nsmul, phase.map_nsmul_eq_pow]

private lemma isolate (t : ι → UnitAddCircle) (M : ι → ℕ) (i : ι) :
    M i * ‖t i‖ * (∏ j, ‖dirichlet (t j) (M j)‖) ≤ ∏ j, (M j : ℝ) := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => (M j : ℝ)) (Finset.mem_univ i),
    ← mul_assoc, mul_assoc (M i : ℝ) ‖t i‖]
  exact mul_le_mul
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (dirichlet_wt ..))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => dirichlet_le ..))
    (by positivity) (by positivity)

/-- Suppose a box has no nonzero kernel element. Then there is a character
which, pulled back, closely approximates any given character on a smaller box. -/
public theorem approximate_character {G : Type} [AddCommGroup G] [Finite G]
    (L : (ι → ℤ) →+ G) (Q : (ι → ℤ) →+ UnitAddCircle)
    (N : ι → ℕ) (pos : ∀ i, 0 < N i)
    (inj : ∀ x, (∀ i, |x i| < 2*(N i : ℤ)) → L x = 0 → x = 0) :
    ∃ χ : G →+ UnitAddCircle, ∀ x, ‖χ (L x) - Q x‖ ≤
      2 ^ Fintype.card ι * ∑ i, |(x i : ℝ)| / N i := by
  classical
  let := Fintype.ofFinite G
  have : Nonempty ((i : ι) → Fin (N i)) := ⟨fun i => ⟨0,pos i⟩⟩
  have inj' (K : ι → ℕ) (hk : ∀ i, K i ≤ 2*N i) :
      Function.Injective (L ∘ vector (N := K)) := by
    intro a b h
    have e : vector a = vector b := by
      apply sub_eq_zero.mp
      apply inj
      · intro i
        simp only [Pi.sub_apply,vector,abs_lt]
        specialize hk i
        omega
      · rw [map_sub,sub_eq_zero]; exact h
    funext i; exact Fin.ext (Int.ofNat_inj.mp (congrFun e i))
  let M i := 2*N i
  obtain ⟨χ,hχ⟩ := prescribed L Q _ _ (inj' N (fun i => by omega)) (inj' M (fun _ => le_rfl))
    (by
      intro a b
      refine ⟨fun i => ⟨(a i : ℕ)+(b i : ℕ), by dsimp [M]; omega⟩, ?_⟩
      ext i; simp [vector])
  let F := χ.comp L - Q
  let t i := F (Pi.single i 1)
  have vol : 0 < ∏ i, (N i : ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast pos i
  have low : ∏ i, (N i : ℝ) ≤ ∏ i, ‖dirichlet (t i) (M i)‖ := by
    rw [← norm_prod, ← vector_sum F]
    simpa [Fintype.card_pi,F] using hχ
  have high (i) : N i * ‖t i‖ ≤ 2 ^ Fintype.card ι := by
    apply (mul_le_mul_iff_left₀ vol).mp
    calc
      _ ≤ M i * ‖t i‖ * (∏ j, ‖dirichlet (t j) (M j)‖) := by
        gcongr
        · dsimp [M]; omega
      _ ≤ ∏ j, (M j : ℝ) := isolate ..
      _ = _ := by simp [M, Finset.prod_mul_distrib]
  refine ⟨χ, fun x => ?_⟩
  have eq : F x = ∑ i, x i • t i := by
    dsimp only [t]
    simp only [← map_zsmul, ← map_sum]
    congr 1; ext i; simp [Finset.sum_apply, Pi.single_apply]
  change ‖F x‖ ≤ _
  rw [eq, Finset.mul_sum]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => (norm_zsmul_le ..).trans ?_
  rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast pos i)]
  change |(x i : ℝ)| * _ * _ ≤ _
  rw [mul_assoc, mul_comm ‖t i‖, mul_comm (2 ^ Fintype.card ι)]
  exact mul_le_mul_of_nonneg_left (high i) (abs_nonneg _)

/-- Exact version when the map from a finite group is injective. -/
public lemma exact_character {G V : Type} [AddCommGroup G] [Finite G]
    [AddCommGroup V] [Finite V]
    (L : V →+ G) (Q : V →+ UnitAddCircle) (h : Function.Injective L) :
    ∃ χ : G →+ UnitAddCircle, ∀ v, χ (L v) = Q v := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite V
  obtain ⟨χ,hχ⟩ := prescribed L Q id id h h (fun a b => ⟨a+b,rfl⟩)
  let e := phase.compAddMonoidHom (χ.comp L - Q)
  have he : e = 0 := by
    by_contra ne
    change _ ≤ ‖∑ v, e v‖ at hχ
    rw [e.sum_eq_ite,ite_eq_right ne,norm_zero] at hχ
    exact not_lt_of_ge hχ (by positivity)
  refine ⟨χ,fun v => ?_⟩
  have hc := chord (χ (L v) - Q v)
  have ep : phase (χ (L v) - Q v) = 1 := by
    change e v = 1; rw [he]; rfl
  rw [ep,sub_self,norm_zero] at hc
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
