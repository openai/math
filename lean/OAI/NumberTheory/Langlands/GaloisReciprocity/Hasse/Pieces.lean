module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Descent
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic.Laws
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Components.Action
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ComponentCover

/-!
# Splitting actual tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open Function

private lemma change {I : Type} {V V' : Type*} {W W' : I → Type*}
    {a : ∀ i, V → W i} (ha : Bijective (fun x i => a i x))
    (e : V ≃ V') (f : ∀ i, W i ≃ W' i) (b : ∀ i, V' → W' i)
    (h : ∀ i x, f i (a i x) = b i (e x)) :
    Bijective (fun x i => b i x) := by
  rw [← e.bijective.of_comp_iff]
  have eq : (fun x i => b i x) ∘ e = (Equiv.piCongrRight f) ∘ (fun x i => a i x) :=
    funext fun x => funext fun i => (h i x).symm
  rw [eq]
  exact (Equiv.piCongrRight f).bijective.comp ha

set_option backward.isDefEq.respectTransparency.types false in
private lemma base {K : Type*} [Field K] {I : Type} [Fintype I]
    {V : Type*} [AddCommGroup V] [Module K V]
    {W : I → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (a : ∀ i, V →ₗ[K] W i) (ha : Bijective (fun x i => a i x))
    (L : Type*) [Field L] [Algebra K L] :
    Bijective (fun x i => (a i).baseChange L x) := by
  classical
  let e := LinearEquiv.ofBijective (LinearMap.pi a) ha
  let f := (e.baseChange K L ..).trans (TensorProduct.piRight K L L W)
  have eq : (fun x i => (a i).baseChange L x) = ⇑f := by
    funext x i
    induction x with
    | tmul x y => simp [f,e]
    | add x y h k => simp [h,k]
  rw [eq]
  exact f.bijective

section
variable [Cohomology] [FiniteDimensionality] {F : Type} [Field F] (ℓ : ℕ) [Fact ℓ.Prime]
  (m : ℕ) (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [NeZero (ℓ : Ω)]

def PiecesLaw : Prop :=
  ∀ {I : Type} [Fintype I] {X : Var Ω} {Y : I → Var Ω} {i : ∀ a, (Y a).obj ⟶ X.obj},
    HTheory.Pieces i → Bijective (fun x a => Cohomology.act ℓ m (i a).left x)

variable (law : PiecesLaw ℓ m Ω)
  {I : Type} [Fintype I] {X : Var F} {Y : I → Var F} {i : ∀ a, (Y a).obj ⟶ X.obj}
  (p : HTheory.Pieces i)

include law p

lemma bar_pieces : Bijective (fun x a => barPull ℓ m Ω (i a) x) := by
  have h : Bijective (fun x a => Cohomology.act ℓ m (Var.fiberMap Ω (i a)) x) := by
    let k := algebraMap F Ω
    let j (a) : ((Y a).change k).obj ⟶ (X.change k).obj :=
      Over.homMk (Var.fiberMap Ω (i a)) rfl
    exact law (i := j) (pieces_base p _ _ (fun a => fiberMap_sq Ω (i a)))
  refine base (fun a => (Var.pull ℓ m Ω (i a)).toLinearMap) ?_ _
  exact change h (X.actual ℓ m Ω).symm.toEquiv
    (fun a => ((Y a).actual ℓ m Ω).symm.toEquiv) _ (fun a => actual_symm ℓ m Ω (i a))


variable (T : RepTrace (QpBar ℓ) (Ω ≃ₐ[F] Ω)) (g : X.obj ⟶ X.obj)

lemma disjoint_test (k : ∀ a, (Y a).obj ⟶ (Y a).obj)
    (comm : ∀ a, k a ≫ i a = i a ≫ g) :
    T.test m Ω X g = ∑ a, T.test m Ω (Y a) (k a) := by
  refine T.split _ _ (bar_pieces ℓ m Ω law p) _ _ ?_
  intro a x _
  have e := congrArg (barPull ℓ m Ω) (comm a).symm
  rw [barPull_comp,barPull_comp] at e
  exact DFunLike.congr_fun e x

lemma nofixed_test
    (h : ∀ a, ∃ b, b ≠ a ∧ ∃ k, k ≫ i b = i a ≫ g) :
    T.test m Ω X g = 0 := by
  refine (T.split _ _ (bar_pieces ℓ m Ω law p) _ (fun _ => 0) ?_).trans
    (Finset.sum_eq_zero (fun _ _ => T.zero _))
  intro a x hx
  obtain ⟨b,hb,k,e⟩ := h a
  replace e := congrArg (barPull ℓ m Ω) e.symm
  rw [barPull_comp,barPull_comp] at e
  refine (DFunLike.congr_fun e x).trans ?_
  change barPull ℓ m Ω k (barPull ℓ m Ω (i b) x) = 0
  rw [hx b hb,map_zero]


omit p

lemma component_test (t : T.test m Ω X g ≠ 0) : X.FixesComponent g := by
  obtain ⟨C,-⟩ := HTheory.componentCover (X := X.obj) ⟨X.smooth,X.proper⟩
  let Y' (a) : Var F := ⟨C.Y a,(C.sp a).smooth,(C.sp a).proper⟩
  by_contra h
  apply t
  refine nofixed_test ℓ m Ω law (Y := Y') C.pieces T g (fun a => ?_)
  obtain ⟨b,k,e⟩ := C.factors_leg g.left a
  have w : k ≫ (C.Y b).hom = (C.Y a).hom := by
    rw [← Over.w (C.inc b), ← Category.assoc,e, Category.assoc,Over.w]
    exact Over.w _
  refine ⟨b,?_, Over.homMk k w, Over.OverMorphism.ext e⟩
  intro eq
  subst b
  have := (C.csp a).conn
  obtain ⟨x⟩ := (inferInstance : Nonempty (C.Y a).left.Pt)
  refine h ⟨ptMap (C.leg a) x,
    (isPreconnected_range (continuous_ptMap (C.leg a))).subset_connectedComponent
      (Set.mem_range_self x) ?_⟩
  exact ⟨ptMap k x, by rw [← ptMap_comp,e,ptMap_comp]⟩

end


attribute [local instance] etaleCohomology

theorem testDescent [FiniteDimensionality] [RAdic.ExistsLaws] [IntegralBC] :
    TestDescent := by
  intro F _ _ ℓ _ m T
  have law : PiecesLaw ℓ m (AlgClosure F) := by
    obtain ⟨c,h⟩ := RAdic.ExistsLaws.laws (NeZero.ne (ℓ : AlgClosure F))
    intro I _ X Y i p
    exact h.basic.disjoint ⟨X.smooth,X.proper⟩ (fun a => ⟨(Y a).smooth,(Y a).proper⟩) p m
  exact {
    component := fun _ g => component_test _ _ _ law T g
    disjoint := fun p g => disjoint_test _ _ _ law p T g
    torsor := fun π h r w mul f => test_torsor _ _ _ π r w mul f h T
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
