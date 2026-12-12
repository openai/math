module

public import OAI.RingTheory.JetDerivatives
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Generation and dimension of truncated jet algebras

A subalgebra surjecting onto the linear coefficients generates the jet
algebra. Equations with bounded tangent corank yield a bound on the
dimension of the quotient. Exponential-coordinate monomials span the
jet algebra when the scale and center coordinates are nonzero.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.RingTheory.Jet

open PolyAction

section

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

theorem top_le_of_top_le_sup_nilpotent_sq (I : Ideal R) (hI : IsNilpotent I)
    (W : Submodule K R) (mul : ∀ a ∈ W, ∀ b ∈ W, a*b ∈ W)
    (h : ⊤ ≤ W ⊔ (I*I).restrictScalars K) : ⊤ ≤ W := by
  have lift (n : ℕ) (hn : 2 ≤ n) : ⊤ ≤ W ⊔ (I^n).restrictScalars K := by
    induction n, hn using Nat.le_induction with
    | base => rwa [pow_two]
    | succ n hn ih =>
      rw [pow_succ]
      apply h.trans
      refine sup_le le_sup_left ?_
      intro x (hx : x ∈ I*I)
      refine Submodule.mul_induction_on hx ?_ (fun _ _ ha hb => add_mem ha hb)
      intro a ha b hb
      obtain ⟨c,hc,u,hu,rfl⟩ := Submodule.mem_sup.mp (ih (Submodule.mem_top (x := a)))
      obtain ⟨d,hd,v,hv,rfl⟩ := Submodule.mem_sup.mp (ih (Submodule.mem_top (x := b)))
      have cI : c ∈ I := by
        simpa using I.sub_mem ha (Ideal.pow_le_self (n := n) (by omega) hu)
      refine Submodule.mem_sup.mpr
        ⟨_, mul c hc d hd, u * (d + v) + v * c, ?_, by ring⟩
      exact (I^n*I).add_mem (Ideal.mul_mem_mul hu hb) (Ideal.mul_mem_mul hv cI)
  obtain ⟨n,hn⟩ := hI
  simpa [pow_add, hn] using lift (n+2) (by omega)

end

variable {ι : Type*} [Finite ι] {r : ℕ}

section
variable {R : Type*} [CommRing R]

theorem mem_ker_constant_pow_of_coeff_eq_zero (z : Jet ι r R) (n : ℕ)
    (hz : ∀ d : ι →₀ ℕ, d.degree < n → coeff d z = 0) :
    z ∈ RingHom.ker constant ^ n := by
  have h : (MvPolynomial.idealOfVars ι R).map (mk r) ≤ RingHom.ker constant :=
    Ideal.map_le_iff_le_comap.mpr <| Ideal.span_le.mpr <|
      Set.range_subset_iff.mpr fun i => show constant (mk r (MvPolynomial.X i)) = 0 from
        constant_X i
  apply Ideal.pow_right_mono h n
  rw [← Ideal.map_pow, ← mk_repr z]
  apply Ideal.mem_map_of_mem
  simpa only [MvPolynomial.mem_pow_idealOfVars_iff', coeff_repr] using hz

theorem mem_ker_constant_sq_of_linearCoeffs_eq_zero (z : Jet ι r R) (hc : constant z = 0) (hl : linearCoeffs z = 0) :
    z ∈ RingHom.ker constant * RingHom.ker constant := by
  rw [← pow_two]
  apply mem_ker_constant_pow_of_coeff_eq_zero
  intro d hd
  rcases (show d.degree = 0 ∨ d.degree = 1 by omega) with h|h
  · rwa [d.degree_eq_zero_iff.mp h, coeff_zero]
  · have : d ∈ {d : ι →₀ ℕ | d.degree = 1} := h
    rw [← Finsupp.range_single_one] at this
    obtain ⟨i,rfl⟩ := this
    exact congrFun hl i

/-- Generation test on linear parts: if a subalgebra exhausts the space of linear
coefficients, it's the whole jet ring. No test needed at order zero. -/
theorem top_le_of_top_le_map_linearCoeffs (W : Submodule R (Jet ι r R))
    (one : 1 ∈ W) (mul : ∀ a ∈ W, ∀ b ∈ W, a*b ∈ W)
    (h : 0 < r → ⊤ ≤ W.map linearCoeffs) : ⊤ ≤ W := by
  apply top_le_of_top_le_sup_nilpotent_sq (RingHom.ker constant) ⟨_, ker_constant_pow⟩ W mul
  intro z _
  have hzl : linearCoeffs z ∈ W.map linearCoeffs := by
    cases r with
    | zero => rw [linearCoeffs_order_zero]; exact zero_mem _
    | succ _ => exact h (by omega) Submodule.mem_top
  obtain ⟨w,hw,e⟩ := hzl
  let c := constant z - constant w
  refine Submodule.mem_sup.mpr
    ⟨_, W.add_mem hw (W.smul_mem c one), z - (w + c • 1), ?_, by abel⟩
  exact mem_ker_constant_sq_of_linearCoeffs_eq_zero _ (by simp [c]) (by simp [e])

end

variable {K : Type*} [Field K]
open Module

theorem exists_top_le_sup_span_of_finrank_le {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (P : Submodule K M) {g : ℕ} (h : finrank K M ≤ finrank K P + g) :
    ∃ v : Fin g → M, ⊤ ≤ P ⊔ Submodule.span K (Set.range v) := by
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  have le : finrank K Q ≤ g := by
    rw [←Submodule.finrank_add_eq_of_isCompl hQ] at h
    exact Nat.le_of_add_le_add_left h
  have ex := Submodule.exists_fun_fin_finrank_span_eq K (Q : Set M)
  rw [Submodule.span_eq] at ex
  obtain ⟨f,-,hf,-⟩ := ex
  let v (j : Fin g) := if t : j.val < finrank K Q then f ⟨j,t⟩ else 0
  refine ⟨v, hQ.sup_eq_top.ge.trans (sup_le_sup_left ?_ _)⟩
  refine hf.ge.trans (Submodule.span_mono (Set.range_subset_iff.mpr ?_))
  exact fun i => ⟨i.castLE le, by simp [v]⟩

theorem exists_top_le_sup_range_of_linearCorank_le (I : Ideal (Jet ι r K)) {g : ℕ}
    (h : 0 < r → finrank K (ι → K) ≤
      finrank K ((I.restrictScalars K).map linearCoeffs) + g) :
    ∃ f : Jet (Fin g) r K →ₐ[K] Jet ι r K,
      ⊤ ≤ I.restrictScalars K ⊔ f.toLinearMap.range := by
  classical
  let W := I.restrictScalars K
  have hv : ∃ v : Fin g → ι → K, 0 < r →
      ⊤ ≤ W.map linearCoeffs ⊔ Submodule.span K (Set.range v) := by
    by_cases hr : 0 < r
    · simpa [hr] using exists_top_le_sup_span_of_finrank_le _ (h hr)
    · simp [hr]
  obtain ⟨v,hv⟩ := hv
  let := Fintype.ofFinite ι
  let z (j : Fin g) : Jet ι r K := ∑ c, v j c • X r c
  let f := subst z (by simp [z])
  refine ⟨f, top_le_of_top_le_map_linearCoeffs _ ?_ ?_ ?_⟩
  · exact Submodule.mem_sup_right ⟨1,map_one f⟩
  · intro a ha b hb
    obtain ⟨x,hx,_,⟨c,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨y,hy,_,⟨d,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hb
    change (x + f c) * (y + f d) ∈ _
    rw [add_mul, mul_add (f c)]
    exact add_mem (Submodule.mem_sup_left (I.mul_mem_right _ hx))
      (add_mem (Submodule.mem_sup_left (I.mul_mem_left _ hy))
        (Submodule.mem_sup_right ⟨_,map_mul f c d⟩))
  · intro hr
    refine (hv hr).trans (sup_le (Submodule.map_mono le_sup_left)
      (Submodule.span_le.mpr <| Set.range_subset_iff.mpr ?_))
    intro j
    refine ⟨z j,Submodule.mem_sup_right ⟨X r j,by simp [f]⟩,?_⟩
    funext c
    simp [z, Finset.sum_apply, linearCoeffs_X hr]

theorem finrank_eq : finrank K (Jet ι r K) = Fintype.card (Mon ι r) := by
  rw [linearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card]

theorem finrank_unit : finrank K (Jet Unit r K) = r + 1 := by
  simp [finrank_eq, Mon.card]

/-- Dimension loss from equations with narrow common tangent. -/
theorem HasTangentCorankBound.finrank_le {σ J : Type*} [Fintype σ] [Fintype J] {g : ℕ}
    {G : J → Jet σ r K} (h : HasTangentCorankBound g G)
    (W : Submodule K (Jet σ r K)) (hW : ∀ j z, G j * z ∈ W) :
    finrank K (Jet σ r K) ≤ finrank K W + Fintype.card (Mon (Fin g) r) := by
  let I := Ideal.span (Set.range G)
  obtain ⟨f,hf⟩ := exists_top_le_sup_range_of_linearCorank_le I (g := g) (by
    intro hr
    rw [Module.finrank_fintype_fun_eq_card]
    apply (h.dim hr).trans
    rw [Matrix.rank_eq_finrank_span_row]
    refine Nat.add_le_add_right (Submodule.finrank_mono
      (Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_))) _
    exact fun j => ⟨_,Ideal.subset_span ⟨j,rfl⟩,rfl⟩)
  have le : I.restrictScalars K ≤ W := by
    intro z hz
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    exact W.sum_mem fun i _ => by rw [mul_comm]; exact hW _ _
  rw [← finrank_top, ← finrank_eq (K := K)]
  exact (Submodule.finrank_mono hf).trans
    ((Submodule.finrank_add_le_finrank_add_finrank ..).trans
      (Nat.add_le_add (Submodule.finrank_mono le) f.toLinearMap.finrank_range_le))

open MvPolynomial

/-- Spanning by monomials through the jet order. Variables needn't vanish at
the center: center them to get a surjective jet substitution, then translate. -/
theorem top_le_of_monomials_mem {σ : Type*} [Finite σ] (x : σ → Jet ι r K)
    (h : 0 < r → ⊤ ≤ Submodule.span K (Set.range (fun i => linearCoeffs (x i))))
    (W : Submodule K (Jet ι r K))
    (hW : ∀ d : Mon σ r, monoEval d.val x ∈ W) :
    ⊤ ≤ W := by
  let c i := -constant (x i)
  let y i := algebraMap K _ (c i) + x i
  let f := subst y (by simp [y,c])
  have wide : ⊤ ≤ f.toLinearMap.range := by
    refine top_le_of_top_le_map_linearCoeffs _ ⟨1,map_one f⟩ ?_ ?_
    · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      exact ⟨_,map_mul f a b⟩
    · intro hr
      refine (h hr).trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr ?_))
      exact fun i => ⟨y i,⟨X r i,by simp [f]⟩,by simp [y]⟩
  have e : aeval y = (aeval x).comp (translate c) := by
    ext i
    simp [y]
  apply wide.trans
  rintro _ ⟨z,rfl⟩
  change f z ∈ _
  rw [← mk_repr z]
  unfold f
  rw [subst_mk, e, AlgHom.comp_apply,
    ← fromCoeffs_coeffVec ((totalDegree_translate_le ..).trans (totalDegree_repr _)),
    aeval_fromCoeffs]
  apply W.sum_mem
  intro d _
  rw [← Algebra.smul_def]
  exact W.smul_mem _ (hW d)

variable [Algebra ℚ K]

/-- Wave monomials span. -/
theorem top_le_of_expCoordinate_monomials_mem {τ : K} {x : ι → K} (hτ : τ ≠ 0) (hx : ∀ i, x i ≠ 0)
    (W : Submodule K (Jet ι r K))
    (hW : ∀ d : Mon ι r, monoEval d.val (expCoordinate r τ x) ∈ W) :
    ⊤ ≤ W := by
  classical
  let := Fintype.ofFinite ι
  refine top_le_of_monomials_mem _ ?_ W hW
  intro hr v _
  have : v = ∑ i, (v i / (x i * τ)) • linearCoeffs (expCoordinate r τ x i) := by
    funext j
    simp [Finset.sum_apply, linearCoeffs_expCoordinate τ x hr, mul_ite, hτ, hx]
  rw [this]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)

theorem top_le_of_expCoordinate_pows_mem {τ t : K} (hτ : τ ≠ 0) (ht : t ≠ 0)
    (W : Submodule K (Jet Unit r K))
    (hW : ∀ j ≤ r, expCoordinate r τ (fun _ => t) () ^ j ∈ W) :
    ⊤ ≤ W := by
  refine top_le_of_expCoordinate_monomials_mem (x := fun _ => t) hτ (fun _ => ht) W ?_
  intro d
  simpa [monoEval_prod, Finsupp.degree_eq_sum] using hW d.val.degree d.le

end OAI.RingTheory.Jet
