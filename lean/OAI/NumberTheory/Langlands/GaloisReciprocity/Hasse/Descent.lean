module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Realization
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.ZetaTransfer

/-!
# Torsor averaging for cyclic étale tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


open _root_.Representation

section
variable {K G H : Type} [Field K] [CharZero K] [Group G] [Group H] [Fintype H]
  {V W : FRep K G} (T : RepTrace K G)

lemma avg_formula (i : V.Hom W) (r : H → W.Hom W)
    (h : Transfer i.toLinearMap (fun g => (r g).toLinearMap))
    (hi : ∀ g x, r g (i x) = i x)
    (a : V.Hom V) (b : W.Hom W) (e : ∀ x, b (i x) = i (a x)) :
    T.val V a = (Fintype.card H : K)⁻¹ * ∑ g, T.val W (b.comp (r g)) := by
  rw [← T.cyclic.sum, ← T.cyclic.smul]
  have eq (x) : (∑ g, b.comp (r g)) x = b ((∑ g, r g) x) := by
    rw [IntertwiningMap.sum_apply,IntertwiningMap.sum_apply,map_sum]
    rfl
  apply T.of_injective i h.injective
  · intro x
    rw [IntertwiningMap.smul_apply, eq, ← map_smul]
    change _ = b (W.averageEnd r _)
    rw [W.averageEnd_fixed r _ (fun g => hi g x),e]
  · intro y
    obtain ⟨t,ht,-⟩ := h
    refine ⟨(Fintype.card H : K)⁻¹ • a (t y), ?_⟩
    have et : i (t y) = (∑ g, r g) y := by
      rw [IntertwiningMap.sum_apply]
      exact (DFunLike.congr_fun ht y).trans (LinearMap.sum_apply ..)
    rw [map_smul, ← e, et, IntertwiningMap.smul_apply, eq]

end


variable {F : Type} [Field F] {X Y Z : Var F}

lemma fiberMap_sq (Ω : Type) [Field Ω] [Algebra F Ω] (π : Y.obj ⟶ X.obj) :
    IsPullback (pb.fst ..) (Var.fiberMap Ω π) π.left (pb.fst ..) :=
  IsPullback.of_bot (by
    have e : π.left ≫ X.obj.hom = Y.obj.hom := Over.w π
    rw [e]
    exact pb.isPullback ..)
    rfl (pb.isPullback ..)

variable (ℓ : ℕ) [Fact ℓ.Prime] (m : ℕ)
  (Ω : Type) [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] [NeZero (ℓ : Ω)]

attribute [local instance] FiniteDimensionality.finite

lemma actual_symm [Cohomology] [FiniteDimensionality] (π : Y.obj ⟶ X.obj) (x) :
    (Y.actual ℓ m Ω).symm (Cohomology.act ℓ m (Var.fiberMap Ω π) x) =
      Var.pull ℓ m Ω π ((X.actual ℓ m Ω).symm x) := by
  apply (Y.actual ℓ m Ω).injective
  obtain ⟨z,rfl⟩ := (X.actual ℓ m Ω).surjective x
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
  exact (Cohomology.iso_pull ℓ m (Var.fiberMap Ω π) z).symm


attribute [local instance] etaleCohomology

variable [IntegralBC] [FiniteDimensionality] {H : Type} [Group H] [Fintype H]
  (π : Y.obj ⟶ X.obj) (r : H → (Y.obj ⟶ Y.obj))
  (w : ∀ g, r g ≫ π = π)
  (mul : ∀ g k, r (g*k) = r g ≫ r k)
  (f : FiberLaw π.left (fun g => (r g).left)) (h : FiniteMap π.left)

include w mul f h

lemma bar_transfer :
    Transfer (barPull ℓ m Ω π).toLinearMap
      (fun g => (barPull ℓ m Ω (r g)).toLinearMap) := by
  let s g := Var.fiberMap Ω (r g)
  have v g : s g ≫ Var.fiberMap Ω π = Var.fiberMap Ω π :=
    congrArg (Var.fiberMap Ω) (w g)
  have : IsScheme (X.fiber Ω) :=
    (X.proper.base (pb.isPullback ..)).finiteType.representable.scheme
  have e : Transfer (Cohomology.act ℓ m (Var.fiberMap Ω π))
      (fun g => Cohomology.act ℓ m (s g)) :=
    Move.transfer_q ℓ m s v
      (fun g k => congrArg (Var.fiberMap Ω) (mul g k))
      (f.base (fiberMap_sq Ω π) s (fun _ => rfl) v)
      (h.base (fiberMap_sq Ω π))
  have q : Transfer (Var.pull ℓ m Ω π).toLinearMap
      (fun g => (Var.pull ℓ m Ω (r g)).toLinearMap) :=
    e.change _ _ (actual_symm ℓ m Ω π) (fun g => actual_symm ℓ m Ω (r g))
  exact q.baseChange (QpBar ℓ)


lemma test_torsor (T : RepTrace (QpBar ℓ) (Ω ≃ₐ[F] Ω))
    (g : X.obj ⟶ X.obj) (k : Y.obj ⟶ Y.obj) (c : k ≫ π = π ≫ g) :
    T.test m Ω X g = (Nat.card H : QpBar ℓ)⁻¹ * ∑ a, T.test m Ω Y (k ≫ r a) := by
  simp only [RepTrace.test,barPull_comp,Nat.card_eq_fintype_card]
  refine avg_formula T _ _ (bar_transfer ℓ m Ω π r w mul f h) ?_ _ _ ?_
  · intro a x
    have e := barPull_comp ℓ m Ω (r a) π
    rw [w] at e
    exact DFunLike.congr_fun e.symm x
  · intro x
    have e := congrArg (barPull ℓ m Ω) c
    rw [barPull_comp,barPull_comp] at e
    exact DFunLike.congr_fun e x

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
