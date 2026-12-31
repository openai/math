module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-!
# A supporting inequality for mean width at a cube

Only monotonicity, Minkowski additivity, normalization on pairs and
isometry invariance are needed. Symmetrize by all coordinate sign flips.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open scoped RealInnerProductSpace

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (n^2))

abbrev Vertex (n : ℕ) := Fin (n^2) → Bool

def sign : Bool → ℝ
  | false => 1
  | true => -1

theorem sign_mul_self (b) : sign b * sign b = 1 := by cases b <;> simp [sign]

variable {n : ℕ}

def dir (v : Vertex n) : Space n :=
  ∑ i, (sign (v i) / n) • EuclideanSpace.basisFun (Fin (n^2)) ℝ i

theorem norm_dir (hn : 0 < n) (v : Vertex n) : ‖dir v‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←real_inner_self_eq_norm_sq, dir, (EuclideanSpace.basisFun (Fin (n^2)) ℝ).orthonormal.inner_sum]
  have h : (n:ℝ) ≠ 0 := by positivity
  simp [div_mul_div_comm, sign_mul_self]
  field_simp

def xor (v : Vertex n) : Equiv.Perm (Vertex n) where
  toFun w i := v i ^^ w i
  invFun w i := v i ^^ w i
  left_inv w := by ext; simp
  right_inv w := by ext; simp

theorem sign_xor (v w : Vertex n) (i) :
    sign (xor v w i) = sign (v i) * sign (w i) := by
  change sign (_ ^^ _) = _
  cases v i <;> cases w i <;> simp [sign]


theorem dir_flip (b : Bool) (v : Vertex n) :
    dir (xor (fun _ => b) v) = sign b • dir v := by
  simp only [dir,sign_xor,mul_div_assoc,Finset.smul_sum,smul_smul]

end OAI.NumberTheory.Langlands.Tensor.Branching

end

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open scoped Pointwise RealInnerProductSpace
open Classical Finset

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

private theorem reflection {e : Fin (n^2) → E} (he : Orthonormal ℝ e)
    (v : Vertex n) :
    ∃ R : E ≃ₗᵢ[ℝ] E, ∀ x, R x = x +
      ∑ i, ((sign (v i) - 1) * ⟪e i,x⟫) • e i := by
  let a (i) := sign (v i) - 1
  let f : E →ₗ[ℝ] E :=
    { toFun := fun x => x + ∑ i, (a i * ⟪e i,x⟫) • e i
      map_add' := by
        intros
        simp only [inner_add_right,mul_add,add_smul,sum_add_distrib]
        abel
      map_smul' := by
        intro r x
        simp only [real_inner_smul_right,RingHom.id_apply,smul_add,smul_sum,
          smul_smul,mul_left_comm r] }
  have norm (x : E) : ‖f x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖x + ∑ i, (a i * ⟪e i,x⟫) • e i‖ ^ 2 = _
    rw [norm_add_sq_real,←real_inner_self_eq_norm_sq (∑ _, _), he.inner_sum]
    rw [add_assoc,add_eq_left,inner_sum,mul_sum,←sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    rw [real_inner_smul_right,←real_inner_comm x]
    simp only [a,starRingEnd_apply,star_trivial]
    linear_combination ⟪e i,x⟫^2 * sign_mul_self (v i)
  let g : E →ₗᵢ[ℝ] E := ⟨f,norm⟩
  exact ⟨LinearIsometryEquiv.ofSurjective g
    (LinearMap.injective_iff_surjective.mp (show Function.Injective f from g.injective)),
    fun _ => rfl⟩

variable (W : Finset E → ℝ)
  (mono : ∀ s t, s.Nonempty → s ⊆ t → W s ≤ W t)
  (add : ∀ s t, s.Nonempty → t.Nonempty → W (s+t) = W s + W t)
  (pair : ∀ x y, W {x,y} = dist x y)
  (iso : ∀ s (R : E ≃ₗᵢ[ℝ] E), W (s.image R) = W s)

include add pair

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem sumWidth {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (x : E) (f : ι → α → E) (s : Finset ι) :
    W (univ.image (fun b : ι → α => x + ∑ i ∈ s, f i (b i))) =
    ∑ i ∈ s, W (univ.image (f i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have t : univ.image (fun _ : ι → α => x) = {x} := by ext; simp [eq_comm]
    simpa [t] using pair x x
  | @insert i s hi ih =>
    have h : univ.image (fun b : ι → α => x + ∑ j ∈ insert i s, f j (b j)) =
        univ.image (f i) + univ.image (fun b : ι → α => x + ∑ j ∈ s, f j (b j)) := by
      ext y
      simp only [mem_image,mem_univ,true_and,mem_add]
      constructor
      · rintro ⟨b,rfl⟩
        exact ⟨_,⟨b i,rfl⟩,_,⟨b,rfl⟩,by rw [sum_insert hi]; abel⟩
      · rintro ⟨_,⟨u,rfl⟩,_,⟨b,rfl⟩,rfl⟩
        refine ⟨Function.update b i u,?_⟩
        rw [sum_insert hi,Function.update_self,add_left_comm x]
        congr 2
        exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
    rw [h,add _ _ (univ_nonempty.image _) (univ_nonempty.image _),ih,sum_insert hi]

include mono iso

/-- A supporting inequality at the cube. -/
public theorem cube (hn : 0 < n) (j : Space n →ₗᵢ[ℝ] E)
    (y : Vertex n → E) :
    2 * n * ∑ v : Vertex n, (1 - dist (j (dir v)) (y v)) ≤
      (Fintype.card (Vertex n) : ℝ) * W (univ.image y) := by
  let e := j ∘ EuclideanSpace.basisFun (Fin (n^2)) ℝ
  have he : Orthonormal ℝ e := j.orthonormal_comp_iff.mpr
    (EuclideanSpace.basisFun (Fin (n^2)) ℝ).orthonormal
  let a (i) := ∑ v : Vertex n, sign (v i) * ⟪e i,y v⟫
  let g (i) b := (sign b * a i) • e i
  let x := (∑ v, y v) - ∑ i, (∑ v, ⟪e i,y v⟫) • e i
  choose R hR using reflection he
  let f (v) := R v ∘ y
  have sub : univ.image (fun v : Vertex n => x + ∑ i, g i (v i)) ⊆
      univ.image (fun b : Vertex n → Vertex n => (0:E) + ∑ s, f s (b s)) := by
    intro z hz
    obtain ⟨v,-,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(xor v).symm,mem_univ _,?_⟩
    rw [zero_add,←Equiv.sum_comp (xor v)]
    simp only [Equiv.symm_apply_apply, f, Function.comp_apply,hR,sign_xor,sum_add_distrib,x]
    rw [sum_comm,sub_add_eq_add_sub,add_sub_assoc,←sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [←sum_smul,g,a,←sub_smul,mul_sum,←sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have h := mono _ _ (univ_nonempty.image _) sub
  rw [sumWidth W add pair,sumWidth W add pair] at h
  have cf v : W (univ.image (f v)) = W (univ.image y) := by dsimp [f]; rw [←image_image,iso]
  simp only [cf,sum_const,card_univ,nsmul_eq_mul] at h
  refine le_trans ?_ h
  calc
    _ ≤ 2 * n * ∑ v, ⟪j (dir v),y v⟫ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun v _ => ?_
      have h' := real_inner_le_norm (j (dir v)) (j (dir v) - y v)
      rw [inner_sub_right,real_inner_self_eq_norm_sq,j.norm_map,norm_dir hn,←dist_eq_norm] at h'
      linarith
    _ = ∑ i, 2 * a i := by
      simp only [dir,map_sum,map_smul,sum_inner,real_inner_smul_left]
      rw [sum_comm]
      simp only [a,mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun v _ => ?_
      dsimp [e]
      field_simp
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [show (univ : Finset Bool) = {false,true} by decide,
        image_insert,image_singleton,pair,dist_eq_norm]
      dsimp [g,sign]
      rw [←sub_smul,norm_smul,he.norm_eq_one,mul_one,Real.norm_eq_abs,
        show 1*a i - -1*a i = 2*a i by ring]
      exact le_abs_self _

end OAI.NumberTheory.Langlands.Tensor.Branching
