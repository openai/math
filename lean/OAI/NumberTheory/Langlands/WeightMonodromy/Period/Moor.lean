module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
public import OAI.NumberTheory.Langlands.LField.Basic
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.Baire
import OAI.LinearAlgebra.Langlands.MaxBasis

/-!
# Sheet global data

Descend to completions of sufficiently large number fields, and form a
lattice of matrix entries with a basis from the Galois group.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open _root_.Matrix Module Filter

variable {p : ℕ} [Fact p.Prime] (σ : AlgClosure ℚ →+* QpBar p)

/-- A choice of coefficient field with short representatives. -/
structure Moor (E : LField) where
  v : FinPlace E
  τ : PEmbedding p v.Comp
  compatible : pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb
  codec : Codec E v.Comp
  emb : codec.emb = algebraMap E v.Comp

namespace Moor

variable {σ} {E : LField} (m : Moor σ E)

abbrev K := m.v.Comp
abbrev O := integers m.K
abbrev ι := (integers m.K).subtype
abbrev j := m.τ.val
abbrev i := m.j.comp m.ι

lemma isometry_j : Isometry m.j := m.τ.2
lemma injective_i : Function.Injective m.i := m.j.injective.comp Subtype.val_injective
lemma prime : (resChar m.K).val = p := m.τ.resChar_eq

lemma j_emb (x : E) : m.j (m.codec.emb x) = σ (E.emb x) := by
  rw [m.emb]; exact DFunLike.congr_fun m.compatible x

open _root_.NumberField in
lemma i_int (x : 𝓞 E) : m.i (m.codec.int x) = σ (E.emb x) := m.j_emb _

lemma mem_range_i {x : QpBar p} (h : x ∈ Set.range m.j) (hx : ‖x‖ ≤ 1) :
    x ∈ Set.range m.i := by
  obtain ⟨x, rfl⟩ := h
  rw [m.isometry_j.norm_map_of_map_zero (map_zero _)] at hx
  exact ⟨⟨x, hx⟩, rfl⟩

lemma exists_of_surjective (h : Function.Surjective (pEmbeddingRes (p := p) (F := E))) :
    Nonempty (Moor σ E) := by
  obtain ⟨⟨v, τ⟩, h⟩ := h (σ.comp E.emb)
  obtain ⟨c, hc⟩ := Codec.exists_codec (algebraMap E v.Comp) v.toPlace.denseRange
  exact ⟨⟨_, _, h, c, hc⟩⟩

lemma eventual (σ : AlgClosure ℚ →+* QpBar p) (x : QpBar p) :
    ∀ᶠ E in atTop, ∀ m : Moor σ E, x ∈ Set.range m.j := by
  filter_upwards [QpBar.eventually_mem_range σ x] with E h m
  exact h _ _ m.compatible

lemma eventual_matrix {r c : Type} [Finite r] [Finite c]
    (σ : AlgClosure ℚ →+* QpBar p) (M : Matrix r c (QpBar p))
    (hb : ∀ i j, ‖M i j‖ ≤ 1) :
    ∀ᶠ E in atTop, ∀ m : Moor σ E, ∃ L : Matrix r c m.O, L.map m.i = M := by
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr
    (fun j => eventual σ (M i j)))] with E h m
  choose x hx using fun i j => m.mem_range_i (h i j m) (hb i j)
  exact ⟨of x, Matrix.ext hx⟩

end Moor

variable {G : Type} [Group G] [TopologicalSpace G] {X : FRep (QpBar p) G}
  {d : ℕ} (b : Basis (Fin d) (QpBar p) X)

lemma eventual_action [CompactSpace G] [IsTopologicalGroup G] (hc : X.IsContinuous)
    (hb : ∀ g i j, ‖X.toMatrix b g i j‖ ≤ 1) :
    ∀ᶠ E in atTop, ∀ m : Moor σ E, ∃ A : G →* BoxMat d m.O,
      ∀ g, m.i.mapMatrix (A g) = X.toMatrix b g := by
  obtain ⟨K, _, h⟩ := hc.exists_finite_matrix ℚ_[p] b
  obtain ⟨y, -, hy⟩ := QpBar.exists_adjoin_of_dense K dense_univ
  filter_upwards [Moor.eventual σ y] with E he m
  obtain ⟨A, ha⟩ := Matrix.exists_hom_lift (X.toMatrix b) m.i m.injective_i (fun g i j =>
    m.mem_range_i (QpBar.adjoin_subset_range m.isometry_j (he m) (hy (h g i j))) (hb g i j))
  exact ⟨A, DFunLike.congr_fun ha⟩

variable {σ} {E : LField} {m : Moor σ E}

/-- The global part of the sheet. -/
structure FieldData (m : Moor σ E) where
  A : G →* BoxMat d m.O
  A_eq (g) : m.i.mapMatrix (A g) = X.toMatrix b g
  basis : Axis d → G
  a : G → Axis d → m.O
  a_basis (i) : a (basis i) = Pi.single i 1
  continuous_a : Continuous a
  V : Matrix (Axis d) (Axis d) m.O
  isUnit_V : IsUnit (m.ι.mapMatrix V)
  V_mul_a (g) : V *ᵥ a g = (A g).vec

open Submodule

private lemma desc_span {K L I G : Type} [Field K] [Field L] [Fintype I]
    (j : K →+* L) (w : G → I → K) (h : span L (Set.range (fun g => j ∘ w g)) = ⊤) :
    span K (Set.range w) = ⊤ := by
  classical
  by_contra hn
  obtain ⟨f, hne, hf⟩ := exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  let F := (Pi.basisFun L I).constr L fun i => j (f (Pi.single i 1))
  have eq (x) : F (j ∘ x) = j (f x) := by
    have e := (Pi.basisFun K I).sum_repr x
    conv_rhs => rw [← e]
    conv_lhs => rw [← (Pi.basisFun L I).sum_repr (j ∘ x)]
    simp only [map_sum, map_smul]
    simp only [F, Basis.constr_basis]
    simp only [Pi.basisFun_repr, Pi.basisFun_apply, Function.comp_apply,
      smul_eq_mul, map_mul]
  have hk : ⊤ ≤ LinearMap.ker F := by
    rw [← h, span_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, eq,
      LinearMap.mem_ker.mp (hf (subset_span (Set.mem_range_self g))), map_zero]
  exact hne (LinearMap.ext (fun x =>
    j.injective (by rw [← eq, LinearMap.mem_ker.mp (hk mem_top), LinearMap.zero_apply, map_zero])))

omit [TopologicalSpace G] in
private lemma vec_span (hs : X.Simple) :
    span (QpBar p) (Set.range (fun g => (X.toMatrix b g).vec)) = ⊤ := by
  let V : BoxMat d (QpBar p) →ₗ[QpBar p] Axis d → QpBar p :=
    { toFun := vec
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hv : Function.Surjective V := fun x => ⟨of (fun i j => x (j,i)), rfl⟩
  let f := V.comp (LinearMap.toMatrix b b).toLinearMap
  change span (QpBar p) (Set.range (f ∘ X.ρ)) = _
  rw [Set.range_comp, ← map_span, hs.span_range, Submodule.map_top, LinearMap.range_eq_top]
  exact hv.comp (LinearMap.toMatrix b b).surjective

lemma eventual_fieldData (σ : AlgClosure ℚ →+* QpBar p)
    [CompactSpace G] [IsTopologicalGroup G] (hc : X.IsContinuous) (hs : X.Simple)
    (hb : ∀ g i j, ‖X.toMatrix b g i j‖ ≤ 1) :
    ∀ᶠ E in atTop, ∀ m : Moor σ E, Nonempty (FieldData b m) := by
  filter_upwards [eventual_action σ b hc hb] with E he m
  obtain ⟨A, hA⟩ := he m
  let w g i := m.ι ((A g).vec i)
  have eq (g) : m.j ∘ w g = (X.toMatrix b g).vec := by rw [← hA]; rfl
  have hw := desc_span m.j w (by rw [funext eq]; exact vec_span b hs)
  have cw : Continuous w := by
    refine continuous_pi (fun i =>
      m.isometry_j.isEmbedding.isInducing.continuous_iff.mpr ?_)
    change Continuous (fun g => (m.j ∘ w g) i)
    simp only [eq]
    exact (hc.matrix b).matrix_elem i.2 i.1
  obtain ⟨B, l, he, hn⟩ := exists_basis_coord_norm_le_one (Pi.basisFun _ _) w hw (fun f =>
    f.continuous_of_finiteDimensional.comp cw)
  let a (g) (i) : m.O := ⟨_, hn g i⟩
  let V := of fun i j => (A (l j)).vec i
  refine ⟨⟨A, hA, l, a, ?_, ?_, V, ?_, ?_⟩⟩
  · intro i; ext j
    change B.repr (w (l i)) j = _
    simp [he, Finsupp.single_apply, Pi.single_apply, eq_comm]
    split <;> rfl
  · exact continuous_pi (fun i =>
      ((B.coord i).continuous_of_finiteDimensional.comp cw).subtype_mk _)
  · have hl : (m.ι.mapMatrix V).col = B := funext he
    rw [← Matrix.linearIndependent_cols_iff_isUnit, hl]
    exact B.linearIndependent
  · intro g; funext i
    apply (integers m.K).subtype_injective
    rw [mulVec, dotProduct, map_sum]
    have h := congrFun (B.sum_repr (w g)) i
    rw [Finset.sum_apply] at h
    refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h
    rw [map_mul, Pi.smul_apply, smul_eq_mul, mul_comm, ← he]
    rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
