module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Big
public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Thick
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated

/-!
# The projection to DA

Basic properties: cone triangles, kernel, rationality.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence.DA

open Cx

variable {k : Type} [Field k] {P P' : PSh k}

lemma exactCell_πcell : Cell.ExactCell (πcell k) :=
  Cell.exactCell_cellY.comp _

lemma π_triangle (f : P ⟶ P') :
    (π k).mapTriangle.obj (coneTriangle f) ∈ distTriang (DA k) :=
  isomorphic_distinguished _
    ((L k).map_distinguished _ (ho_triangle f)) _
    (((K k).mapTriangleCompIso (L k)).app _)

lemma zero_L (X : HoP k) : IsZero ((L k).obj X) ↔ acyclic k X :=
  Verdier.kernel_obj _ _ _

lemma zero_π (h : DAgm.IsEtaleZero P) : IsZero ((π k).obj P) :=
  (zero_L _).mpr (Verdier.le_localHull _ _ (.etale _ h))

open AlgebraicGeometry in
lemma etale_of_torsion (h : ∀ X i (x : (P.obj X).H i), ∃ n : ℕ, n ≠ 0 ∧ n • x = 0) :
    DAgm.IsEtaleZero P := by
  intro X i x p
  obtain ⟨n,u,v⟩ := h _ i x
  refine ⟨X,𝟙 X,p,n,?_,rfl,u,?_⟩
  · simp; infer_instance
  · simpa using v

lemma iso_π (f : P ⟶ P') :
    IsIso ((π k).map f) ↔ IsZero ((π k).obj (coneF f)) :=
  (Triangle.isZero₃_iff_isIso₁ _ (π_triangle f)).symm

lemma iso_π_qiso (f : P ⟶ P') (h : ∀ X, (f.app X).Qiso) : IsIso ((π k).map f) := by
  refine (iso_π f).mpr (zero_π (etale_of_torsion (fun X i x => ⟨1,one_ne_zero,?_⟩)))
  exact ((cone.les _).bijective_f_iff.mp (h X) i).allEq ..

lemma iso_π_num (P : PSh k) (n : ℕ) (ne : n ≠ 0) : IsIso ((π k).map (n • 𝟙 P)) := by
  refine (iso_π _).mpr (zero_π (etale_of_torsion ?_))
  intro X i x
  let f := (n • 𝟙 P).app X
  have hf (j) (y) : f.H j y = n • y := by
    unfold f
    clear x f ne
    induction n with
    | zero => simp
    | succ n ih => simpa [succ_nsmul] using ih
  change (cone f).H i at x
  let d := (cone.les f)
  obtain ⟨y,hy⟩ := (d.right rfl (n • x)).mp (by
    rw [map_nsmul, ← hf]
    exact (d.left rfl).apply_apply_eq_zero _)
  exact ⟨n * n,mul_ne_zero ne ne,by
    rw [mul_smul, ← hy, ← map_nsmul, ← hf]
    exact (d.mid i).apply_apply_eq_zero _⟩

lemma iso_num (X : DA k) (n : ℕ) (ne : n ≠ 0) : IsIso (n • 𝟙 X) := by
  let i := (π k).objObjPreimageIso X
  rw [← isIso_comp_left_iff i.hom, Preadditive.comp_nsmul, Category.comp_id,
    ← Category.id_comp i.hom, ← Preadditive.nsmul_comp, isIso_comp_right_iff,
    ← (π k).map_id, ← (π k).map_nsmul]
  exact iso_π_num _ _ ne

instance : Linear ℚ (DA k) := RatLin.linear iso_num

end OAI.NumberTheory.Transcendence.DA
