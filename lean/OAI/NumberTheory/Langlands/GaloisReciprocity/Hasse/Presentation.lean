module

public import OAI.NumberTheory.Langlands.FRepMatrix
public import OAI.NumberTheory.Langlands.FRep.ScalarSimple
public import OAI.NumberTheory.Langlands.FRep.ScalarOp
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.System
public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Hasse system presentations

A finite étale right torsor and coefficient representation give
a Piece, whether over a connected component or the whole variety.
Hence also System, by finite sums or just one Piece.
We don't require the torsor condition to make the construction.

We use the descent-data convention for finite-monodromy local systems:
presented on a finite étale right torsor with coefficients in U as in the
ms. On Y the constant system; transition between y and y·g via ρ(g)
(from latter to former). An isomorphism is a family of locally constant
linear isomorphisms respecting transition (sections of constant
coefficient systems and constant matrix systems = locally constant
functions). We bridge this to our SelfDual criterion.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space

variable {F E : Type} [Field F] [Field E]
variable {G : Type} [Group G] [Fintype G]
variable (X : Var F) {Y : Space ℤ} (π : Y ⟶ X.obj.left)

structure Presentation where
  etale : Etale π
  finite : FiniteMap π
  right : G → End Y
  right_one : right 1 = 𝟙 _
  right_mul : ∀ g h, right (g * h) = right g ≫ right h
  over : ∀ g, right g ≫ π = π

variable {X π}

namespace Presentation

variable (T : Presentation (G := G) X π)

def total : Var F := {
  obj := Over.mk (π ≫ X.obj.hom)
  smooth := T.etale.smooth.comp X.smooth
  proper := T.finite.proper.comp X.proper
}

noncomputable def piece (U : FRep E G) : Piece F E where
  Y := T.total
  G := G
  right g := Over.homMk (T.right g) (by
    change T.right g ≫ π ≫ _ = _
    rw [← Category.assoc, T.over]
    rfl)
  right_one := Over.OverMorphism.ext T.right_one
  right_mul g h := Over.OverMorphism.ext (T.right_mul g h)
  U := U

/-- Descent-data isomorphism in a common presentation torsor. -/
def DescentIso (U V : FRep E G) : Prop :=
  ∃ e : Y.Pt → U ≃ₗ[E] V, IsLocallyConstant e ∧
    ∀ g y u, e y (U.ρ g u) = V.ρ g (e (ptMap (T.right g) y) u)

omit [Fintype G] in
lemma char_of_descentIso {U V : FRep E G} (h : T.DescentIso U V) (g : G)
    (fix : ∃ y, ptMap (T.right g) y ∈ connectedComponent y) :
    U.char g = V.char g := by
  obtain ⟨e,lc,eq⟩ := h
  obtain ⟨y,hy⟩ := fix
  have cy := lc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy
    mem_connectedComponent
  have : (e y).conj (U.ρ g) = V.ρ g := LinearMap.ext fun v => by
    change e y (U.ρ g ((e y).symm v)) = _
    rw [eq, cy, LinearEquiv.apply_symm_apply]
  rw [FRep.char, FRep.char, ← this, LinearMap.trace_conj']

lemma selfDual {U : FRep E G} (h : T.DescentIso U U.dual) :
    (T.piece U).SelfDual := fun g => T.char_of_descentIso h g


lemma selfDual_map {K : Type} [Field K] {U : FRep E G} (ι : E →+* K)
    (h : T.DescentIso (U.map ι) (U.map ι).dual) :
    (T.piece U).SelfDual := by
  intro (g : G) hg
  change U.char g = U.dual.char g
  have := T.char_of_descentIso h g hg
  apply ι.injective
  simpa only [FRep.char_dual, FRep.char_map] using this

end Presentation
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

/-! ## Number-field models for arbitrary complex representations -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open FRep

section
variable (k : Type) [Field k] [IsAlgClosed k]
  {K : Type} [Field K] [Algebra k K] {G : Type} [Group G] [Finite G]


private lemma simple_small (X : FRep K G) (h : X.Simple) :
    ∃ Y : FRep k G, (Y.map (algebraMap k K)).Iso X := by
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let := Module.compHom X (algebraMap k K)
  have : IsScalarTower k K X := .of_algebraMap_smul fun _ _ => rfl
  let ρ : Representation k G X := {
    toFun := fun g => (X.ρ g).restrictScalars k
    map_one' := by rw [map_one]; rfl
    map_mul' := fun g g' => by rw [map_mul]; rfl }
  let W := Submodule.span k (Set.range (fun g => ρ g x))
  have : FiniteDimensional k W := .span_of_finite k (Set.finite_range _)
  let Z := FRep.of (ρ.subrepresentation W fun g => Submodule.span_le.mpr (by
    rintro _ ⟨g',rfl⟩
    exact Submodule.subset_span ⟨g * g', by dsimp only; rw [map_mul]; rfl⟩))
  have : x ∈ W := Submodule.subset_span ⟨1, by dsimp only; rw [map_one]; rfl⟩
  obtain ⟨S,hs⟩ := Z.exists_simple_sub (Z.dim_pos_iff.mpr
    ⟨⟨⟨x,this⟩,0,fun e => hx (congrArg (Subtype.val : W → X) e)⟩⟩)
  refine ⟨Z.sub S, ((hs.map _).homDim_pos_iff h).mp ((homDim_pos ..).mpr ?_)⟩
  let i : Z.sub S →ₛₗ[algebraMap k K] X := {
    toFun := fun y => y.val.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

  have := hs.nontrivial
  obtain ⟨y,hy⟩ := exists_ne (0 : Z.sub S)
  refine ⟨liftMap i (fun _ _ => rfl), fun e => hy (Subtype.ext (Subtype.ext ?_))⟩
  change i y = 0
  rw [← liftMap_toMap i (fun _ _ => rfl), e]
  rfl

private lemma rep_small [CharZero K] (X : FRep K G) :
    ∃ Y : FRep k G, (Y.map (algebraMap k K)).Iso X := by
  apply X.semisimple_of_finite.induction
  · rintro _ _ e ⟨Y,hY⟩; exact ⟨Y,hY.trans e⟩
  · exact ⟨0,map_zero_iso ..⟩
  · rintro X Z h _ ⟨W,hW⟩
    obtain ⟨Y,hY⟩ := simple_small k X h
    exact ⟨Y.prod W, (map_prod_iso ..).trans (hY.prod hW)⟩

end


/-- For any finite list of complex representations as input on finite
groups, e.g. for torsor presentations on components, we may take a
model over a common number field. -/
theorem coefficient_models {ι : Type} [Finite ι] {G : ι → Type}
    [∀ a, Group (G a)] [∀ a, Finite (G a)]
    (U : ∀ a, FRep ℂ (G a)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (σ : E →+* ℂ),
      ∀ a, ∃ V : FRep E (G a), (V.map σ).Iso (U a) := by
  let k := algebraicClosure ℚ ℂ
  have : IsAlgClosure ℚ k := algebraicClosure.isAlgClosure ..
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
  choose W hW using fun a => rep_small k (U a)
  let S := ⋃ a, ⋃ g, ⋃ i, Set.range ((W a).toMatrix (Module.finBasis k (W a)) g i)
  have hS : S.Finite :=
    Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_iUnion fun _ =>
      Set.finite_range _
  have := hS.fintype
  let E := IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun _ _ =>
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral
  refine ⟨E, inferInstance, NumberField.of_module_finite ℚ E,
    (algebraMap k ℂ).comp (algebraMap E k), fun a => ?_⟩
  obtain ⟨V,hV⟩ := (W a).exists_map_iso_of_toMatrix
    (Module.finBasis k _) (algebraMap E k)
    (fun g i j => ⟨⟨_,IntermediateField.subset_adjoin _ S (Set.mem_iUnion.mpr ⟨a,
      Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨i,j,rfl⟩⟩⟩)⟩,rfl⟩)

  exact ⟨V, (V.map_map ..).symm.trans ((hV.map _).trans (hW a))⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
