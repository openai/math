module

public import OAI.NumberTheory.Langlands.GM.Common
public import OAI.NumberTheory.Langlands.FRep.Algebraic

/-!
# Matrix coordinates and transport
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LAG

variable {k : Type} [Field k]

section Linear

variable {m n : Type*} [Finite m] [Finite n]

private theorem regular_dual_matrix (f : Matrix m n k →ₗ[k] k) : Regular k f := by
  classical
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  let g (i : m) (j : n) := f.comp (Matrix.singleLinearMap k i j)
  have h : Regular k (fun x : Matrix m n k => ∑ i, ∑ j, g i j (x i j)) :=
    regular_finset_sum fun i _ => regular_finset_sum fun j _ =>
      (regular_matrix_elem i j).linear (g i j)
  apply h.congr
  intro x
  have hh := congrArg f (Matrix.matrix_eq_sum_single x).symm
  simp only [map_sum] at hh
  exact hh

private def LinMat (k : Type) (m n : Type*) := Matrix m n k

private instance : Coord k (LinMat k m n) := linearCoord k (Matrix m n k)

instance : LinearCoord k (Matrix m n k) where
  adjoin_eq := le_antisymm
    (Algebra.adjoin_le (Set.forall_mem_range.mpr fun f => (regular_dual_matrix f).mem))
    (by
      have h : Regular k (Y := Matrix m n k) (fun x : LinMat k m n => x) :=
        regular_matrix_iff.mpr fun i j =>
        regular_iff_mem.mpr (by
          change (fun x : Matrix m n k => x i j) ∈
            Algebra.adjoin k (Set.range (fun f : Matrix m n k →ₗ[k] k => ⇑f))
          exact Algebra.subset_adjoin ⟨Matrix.entryLinearMap k k i j,rfl⟩)
      exact fun _ hf => h hf)

end Linear

variable {n : Type} [Fintype n] [DecidableEq n]

theorem _root_.OAI.NumberTheory.Langlands.FRep.algebraic_iff_toMatrix
    {G : Type*} [Group G] [Coord k G] (X : FRep k G) (b : Module.Basis n k X) :
    X.Algebraic ↔ Regular k (X.toMatrix b) := by
  rw [FRep.algebraic_iff]
  refine ⟨fun h => h.linear (LinearMap.toMatrix b b).toLinearMap, fun h => ?_⟩
  exact (h.linear (LinearMap.toMatrix b b).symm.toLinearMap).congr
    fun g => (LinearMap.toMatrix b b).symm_apply_apply (X.ρ g)

theorem _root_.OAI.NumberTheory.Langlands.FRep.algebraic_ofMatrix_iff
    {G : Type*} [Group G] [Coord k G] (f : G →* M n k) :
    (FRep.ofMatrix f).Algebraic ↔ Regular k f := by
  rw [FRep.algebraic_iff_toMatrix _ (FRep.ofMatrixBasis f), FRep.toMatrix_ofMatrixBasis]

theorem taut_algebraic (G : Subgroup (Gl n k)) : (taut G).Algebraic :=
  (FRep.algebraic_ofMatrix_iff _).mpr regular_subtype_val.units_val

theorem regular_gl_iff {X : Type*} [Coord k X] {f : X → Gl n k} :
    Regular k f ↔
      (∀ i j, Regular k fun x => (f x).val i j) ∧
      (∀ i j, Regular k fun x => (f x)⁻¹.val i j) := by
  rw [regular_units_iff, regular_matrix_iff, regular_matrix_iff]

variable (n k) in
def glGenerators : Set (Gl n k → k) :=
  {f | (∃ i j, f = fun x => x.val i j) ∨
       (∃ i j, f = fun x => x⁻¹.val i j)}

private def PreGL (n k : Type) [Fintype n] [DecidableEq n] [Field k] := Gl n k

private instance : Coord k (PreGL n k) where
  algebra := Algebra.adjoin k (glGenerators k n)
  separates := by
    intro x y h
    change (@Eq (Gl n k)) x y
    refine Units.ext (Matrix.ext fun i j => ?_)
    exact h _ (Algebra.subset_adjoin (show _ ∈ glGenerators k n from .inl ⟨i,j,rfl⟩))

theorem coord_gl_eq_adjoin : coord k (Gl n k) = Algebra.adjoin k (glGenerators k n) := by
  apply le_antisymm
  · have h : Regular k (Y := Gl n k) (fun x : PreGL n k => x) := by
      erw [regular_gl_iff]
      constructor
      · exact fun i j => regular_iff_mem.mpr (Algebra.subset_adjoin (Or.inl ⟨i,j,rfl⟩))
      · exact fun i j => regular_iff_mem.mpr (Algebra.subset_adjoin (Or.inr ⟨i,j,rfl⟩))
    exact fun _ hf => h hf
  · apply Algebra.adjoin_le
    rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
    · exact (regular_id.units_val.matrix_elem i j).mem
    · exact (regular_id.inv.units_val.matrix_elem i j).mem

theorem regular_gl_induction {P : (Gl n k → k) → Prop}
    (const : ∀ c, P (fun _ => c))
    (entry : ∀ i j, P (fun x => x.val i j))
    (inv : ∀ i j, P (fun x => x⁻¹.val i j))
    (add : ∀ f g, P f → P g → P (f + g))
    (mul : ∀ f g, P f → P g → P (f * g))
    {f : Gl n k → k} (hf : Regular k f) : P f := by
  rw [regular_iff_mem, coord_gl_eq_adjoin] at hf
  refine Algebra.adjoin_induction (p := fun x _ => P x)
    ?_ const (fun x y _ _ => add x y) (fun x y _ _ => mul x y) hf
  rintro _ (⟨i,j,rfl⟩|⟨i,j,rfl⟩)
  · exact entry _ _
  · exact inv _ _

theorem regular_subgl_induction {G : Subgroup (Gl n k)} {P : (G → k) → Prop}
    (const : ∀ c, P (fun _ => c))
    (entry : ∀ i j, P (fun x => x.val.val i j))
    (inv : ∀ i j, P (fun x => x.val⁻¹.val i j))
    (add : ∀ f g, P f → P g → P (f + g))
    (mul : ∀ f g, P f → P g → P (f * g))
    {f : G → k} (hf : Regular k f) : P f := by
  obtain ⟨g,hg,h⟩ := hf.extend_subtype
  rw [← funext h]
  exact regular_gl_induction (P := fun p => P (p ∘ Subtype.val))
    const entry inv (fun _ _ => add _ _) (fun _ _ => mul _ _) hg

variable {l : Type} [Field l]

theorem _root_.OAI.NumberTheory.Langlands.LAG.Regular.glCongr {f : Gl n k → k} (hf : Regular k f) (e : k ≃+* l) :
    Regular l (fun x => e (f (GM.glCongr e.symm x))) := by
  apply regular_gl_induction
    (P := fun f => Regular l (fun x => e (f (GM.glCongr e.symm x)))) _ _ _ _ _ hf
  · exact fun _ => regular_const
  · intro i j
    simp only [coe_glCongr, Matrix.map_apply, RingEquiv.apply_symm_apply]
    exact regular_id.units_val.matrix_elem i j
  · intro i j
    simp only [← map_inv, coe_glCongr, Matrix.map_apply, RingEquiv.apply_symm_apply]
    exact regular_id.inv.units_val.matrix_elem i j
  · intro f g hf hg
    simp only [Pi.add_apply, map_add]
    exact hf.add hg
  · intro f g hf hg
    simp only [Pi.mul_apply, map_mul]
    exact hf.mul hg

theorem mapsTo_glCongr {s : Set (Gl n k)} {t : Set (Gl n l)}
    {e : k ≃+* l} (h : Set.MapsTo (glCongr e) s t) :
    Set.MapsTo (glCongr e) (zClosure k s) (zClosure l t) := by
  intro x hx f hf hvan
  have hf' : Regular k (fun x => e.symm (f (glCongr e x))) :=
    (regular_iff_mem.mpr hf).glCongr e.symm
  apply e.symm.injective
  rw [map_zero]
  exact hx hf'.mem fun y hy => by rw [hvan _ (h hy), map_zero]

theorem _root_.OAI.NumberTheory.Langlands.LAG.ZClosed.preimage_glCongr {s : Set (Gl n k)} (h : ZClosed k s)
    (e : l ≃+* k) : ZClosed l ((glCongr e) ⁻¹' s) :=
  fun _ hx => h (mapsTo_glCongr (Set.mapsTo_preimage _ _) hx)

theorem _root_.OAI.NumberTheory.Langlands.LAG.ZClosed.glCongr {s : Set (Gl n k)} (h : ZClosed k s)
    (e : k ≃+* l) : ZClosed l ((GM.glCongr e) '' s) := by
  rw [show (GM.glCongr e) '' s = _ from (GM.glCongr e).toEquiv.image_eq_preimage_symm s]
  exact h.preimage_glCongr e.symm

theorem _root_.OAI.NumberTheory.Langlands.LAG.ZIrred.glCongr {s : Set (Gl n k)} (h : ZIrred k s)
    (e : k ≃+* l) : ZIrred l ((GM.glCongr e) '' s) where
  nonempty := h.nonempty.image _
  subset_or := by
    intro a b ha hb
    simp only [Set.image_subset_iff, Set.preimage_union]
    exact h.subset_or (ha.preimage_glCongr e) (hb.preimage_glCongr e)

theorem _root_.OAI.NumberTheory.Langlands.LAG.ZClosed.changeGrp {M : Type*} [Coord k M] [Group M] [RegularGroup k M]
    {G : Subgroup M} (h : ZClosed k (G : Set M)) (x : M) :
    ZClosed k ((GM.changeGrp G x) : Set M) := by
  have he : (GM.changeGrp G x : Set M) = (fun y => x⁻¹*y*x) ⁻¹' G :=
    Set.ext fun _ => mem_changeGrp
  rw [he]
  exact h.preimage (by fun_prop)

end OAI.NumberTheory.Langlands.GM
