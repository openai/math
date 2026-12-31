module

public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.PeriodFrame

/-!
# Coordinates for periods

In the induced basis of the period tensor, invariance is a matrix equation.
Under regularity, admissibility is equivalent to a square invertible solution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open Module
open scoped TensorProduct

variable {k E X Y A B : Type} [Field k] [Field E] [Algebra k E]
    [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PT

variable [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module E Y]
    (b : Basis ι E X)

local notation "S" => E ⊗[k] A

/-- Coordinates on the period tensor in a basis. -/
def coords : PT k E X A ≃ₗ[S] (ι → S) :=
  (Algebra.TensorProduct.basis S b).equivFun

@[simp] theorem coords_tmul (x : X) (a : A) (i : ι) :
    coords b (tmul k E x a) i = b.repr x i ⊗ₜ[k] a := by
  change (Algebra.TensorProduct.basis S b).equivFun (((1 : E) ⊗ₜ[k] a) ⊗ₜ[E] x) i = _
  rw [Basis.equivFun_apply, Algebra.TensorProduct.basis_repr_tmul,
    Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, mul_comm,
    ← Algebra.smul_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem coords_symm_apply (v : ι → S) :
    (coords b).symm v = ∑ i, v i ⊗ₜ[E] b i := by
  rw [coords, Basis.equivFun_symm_apply]
  simp only [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem coords_map_right (g : A →ₗ[k] B) (x : PT k E X A) (i : ι) :
    coords b (map LinearMap.id g x) i = g.baseChange E (coords b x i) := by
  induction x using PT.induction_on with
  | zero => simp
  | add _ _ h h' => rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, h, h']
  | tmul _ _ => rw [map_tmul, LinearMap.id_apply, coords_tmul, coords_tmul, LinearMap.baseChange_tmul]

theorem coords_rmul (a : A) (x : PT k E X A) (i : ι) :
    coords b (rmul k E X a x) i = ((1 : E) ⊗ₜ[k] a) * coords b x i := by
  rw [← one_tmul_smul, map_smul]; rfl

variable [DecidableEq ι]

theorem coords_map_left (c : Basis κ E Y) (f : X →ₗ[E] Y) (x : PT k E X A) :
    coords c (map f LinearMap.id x) =
      ((LinearMap.toMatrix b c f).map (algebraMap E S)).mulVec (coords b x) := by
  have he : map f LinearMap.id x = f.baseChange S x := by
    induction x using TensorProduct.inductionOn with
    | add _ _ ih ih' => rw [map_add, ih, ih', map_add]
    | tmul s x =>
      rw [map, TensorProduct.map_tmul, LinearMap.baseChange_tmul, LinearMap.baseChange_id]
      rfl
  rw [he, coords, coords, ← LinearMap.toMatrix_baseChange, Basis.equivFun_apply,
    Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

theorem coords_map (c : Basis κ E Y) (f : X →ₗ[E] Y) (g : A →ₗ[k] B) (x : PT k E X A) :
    coords c (map f g x) =
      ((LinearMap.toMatrix b c f).map (algebraMap E (E ⊗[k] B))).mulVec
        (fun i => g.baseChange E (coords b x i)) := by
  rw [← show map f LinearMap.id (map LinearMap.id g x) = map f g x by
        rw [map_map, LinearMap.comp_id, LinearMap.id_comp],
      coords_map_left b c, funext (coords_map_right b g x)]

end PT

namespace FRep

variable {G : Type} [Group G] [DecidableEq ι] (X : FRep E G)
    (σ : Representation k G A) (b : Basis ι E X)

local notation "S" => E ⊗[k] A

theorem coords_diag (g : G) (x : PT k E X A) :
    PT.coords b (X.diag σ g x) =
      ((X.toMatrix b g).map (algebraMap E S)).mulVec
        (fun i => (σ g).baseChange E (PT.coords b x i)) :=
  PT.coords_map ..

theorem mem_periods_coords_iff {x : PT k E X A} :
    x ∈ X.periods σ ↔ ∀ g,
      ((X.toMatrix b g).map (algebraMap E S)).mulVec
        (fun i => (σ g).baseChange E (PT.coords b x i)) = PT.coords b x := by
  simp only [← coords_diag, EmbeddingLike.apply_eq_iff_eq, mem_periods]

omit [Fintype κ] in
theorem mem_periods_col_iff {M : Matrix ι κ S} :
    (∀ j, (PT.coords b).symm (M.col j) ∈ X.periods σ) ↔
      ∀ g, (X.toMatrix b g).map (algebraMap E S) * M.map ((σ g).baseChange E) = M := by
  simp only [mem_periods_coords_iff X σ b, LinearEquiv.apply_symm_apply]
  exact ⟨fun h g => Matrix.ext fun i j => congrFun (h j g) i,
    fun h j g => funext fun i => congrArg (· i j) (h g)⟩

theorem frame_of_matrix {M : Matrix ι ι S} (hu : IsUnit M)
    (hm : ∀ g, (X.toMatrix b g).map (algebraMap E S) * M.map ((σ g).baseChange E) = M) :
    ∃ c : X.Frame σ ι, ∀ j, PT.coords b (c.1 j) = M.col j := by
  let d := Algebra.TensorProduct.basis S b
  let v (j : ι) := (PT.coords b).symm (M.col j)
  have hv j : PT.coords b (v j) = M.col j := LinearEquiv.apply_symm_apply ..
  have he : d.toMatrix v = M := Matrix.ext fun i j => by
    have h := hv j
    rw [PT.coords, Basis.equivFun_apply] at h
    exact congrFun h i
  rw [← he, Matrix.isUnit_iff_isUnit_det, ← Basis.det_apply, ← d.is_basis_iff_det] at hu
  let c := Basis.mk hu.1 hu.2.ge
  have hc : ⇑c = v := Basis.coe_mk ..
  have h : ∀ j, c j ∈ X.periods σ := by rw [hc]; exact (mem_periods_col_iff ..).2 hm
  exact ⟨⟨c, h⟩, fun j => show PT.coords b (c j) = _ by rw [hc, hv]⟩

theorem admissible_of_matrix {M : Matrix ι ι S} (hu : IsUnit M)
    (hm : ∀ g, (X.toMatrix b g).map (algebraMap E S) * M.map ((σ g).baseChange E) = M) :
    X.Admissible σ :=
  (frame_of_matrix X σ b hu hm).choose.admissible

variable {X σ}

theorem Frame.matrix (c : X.Frame σ ι) :
    ∃ M : Matrix ι ι S, IsUnit M ∧
      (∀ g, (X.toMatrix b g).map (algebraMap E S) * M.map ((σ g).baseChange E) = M) ∧
      ∀ j, PT.coords b (c.1 j) = M.col j := by
  let d := Algebra.TensorProduct.basis S b
  have h j : PT.coords b (c.1 j) = (d.toMatrix c.1).col j := by
    rw [PT.coords, Basis.equivFun_apply]
    rfl
  refine ⟨d.toMatrix c.1, ?_, (mem_periods_col_iff ..).1 fun j => ?_, h⟩
  · rw [Matrix.isUnit_iff_isUnit_det, ← Basis.det_apply]
    exact d.isUnit_det c.1
  · rw [← h, LinearEquiv.symm_apply_apply]
    exact c.2 j

variable {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Infinite E]

theorem Admissible.matrix {e : K →ₐ[k] A}
    (h : X.Admissible σ) (hr : RegularAction σ e) (b : Basis ι E X) :
    ∃ M : Matrix ι ι S, IsUnit M ∧
      ∀ g, (X.toMatrix b g).map (algebraMap E S) * M.map ((σ g).baseChange E) = M := by
  obtain ⟨c⟩ := h.frame hr b
  obtain ⟨M, hu, hm, -⟩ := c.matrix b
  exact ⟨M, hu, hm⟩

end FRep

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- Transport a period matrix equation through a ring map. -/
theorem map_period_matrix
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    {M : Matrix ι ι S} {U : Matrix ι ι R} {a : R → S} {g : S → S}
    (h : U.map a * M.map g = M) (f : S →+* T)
    {b : R → T} (ha : ∀ x, f (a x) = b x)
    {g' : T → T} (hg : ∀ x, f (g x) = g' (f x)) :
    U.map b * (M.map f).map g' = M.map f := by
  calc
    _ = (U.map a).map f * (M.map g).map f :=
      congrArg₂ (· * ·) (Matrix.ext fun _ _ => (ha _).symm)
        (Matrix.ext fun _ _ => (hg _).symm)
    _ = _ := by rw [← Matrix.map_mul, h]

namespace FRep

variable {G : Type} [Group G] (X : FRep k G) (σ : Representation k G A)

theorem admissible_of_matrix' (b : Basis ι k X)
    {M : Matrix ι ι A} (hu : IsUnit M)
    (hm : ∀ g, (X.toMatrix b g).map (algebraMap k A) * M.map (σ g) = M) :
    X.Admissible σ := by
  let f := (Algebra.TensorProduct.lid k A).symm
  let f' := f.toAlgHom.toRingHom
  exact X.admissible_of_matrix σ b (hu.map f'.mapMatrix) fun g =>
    map_period_matrix (hm g) f' (fun x => f.commutes x) fun x =>
      (LinearMap.baseChange_tmul (σ g) _ x).symm

variable {X σ} {K : Type} [Field K] [Algebra k K] [FiniteDimensional k K] [Infinite k]

theorem Admissible.matrix' {e : K →ₐ[k] A}
    (h : X.Admissible σ) (hr : RegularAction σ e) (b : Basis ι k X) :
    ∃ M : Matrix ι ι A, IsUnit M ∧
      ∀ g, (X.toMatrix b g).map (algebraMap k A) * M.map (σ g) = M := by
  obtain ⟨M, hu, hm⟩ := h.matrix hr b
  let f := Algebra.TensorProduct.lid k A
  let f' := f.toAlgHom.toRingHom
  refine ⟨M.map f', hu.map f'.mapMatrix, fun g =>
    map_period_matrix (hm g) f' (fun x => f.commutes x) fun x => ?_⟩
  obtain ⟨y, rfl⟩ := f.symm.surjective x
  change f _ = σ g (f (f.symm y))
  rw [f.apply_symm_apply]
  change f ((σ g).baseChange k ((1 : k) ⊗ₜ[k] y)) = _
  rw [LinearMap.baseChange_tmul]
  exact f.apply_symm_apply _

end FRep

end OAI.NumberTheory.Langlands
