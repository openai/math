module

public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Field.Rat
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Decomposing diagram identity into parts through resets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe
open CategoryTheory

variable {I C : Type} [Category.{0} C] [Fintype I]

/-- The identity splits as sum of maps through the individual restrictions. -/
def Split {D : Type*} [Category* D] [Preadditive D]
    (R : I → (C ⥤ C)) (F : C ⥤ D) : Prop :=
  ∃ (f : ∀ i, F ⟶ R i ⋙ F) (g : ∀ i, R i ⋙ F ⟶ F), ∑ i, f i ≫ g i = 𝟙 F

namespace Split

variable {D : Type*} [Category* D] [Preadditive D]

theorem of_leftOp {F : C ⥤ Dᵒᵖ} {R}
    (h : Split (fun i : I => (R i).op) F.leftOp) : Split R F := by
  obtain ⟨f,g,e⟩ := h
  refine ⟨fun i => (g i).rightOp, fun i => (f i).rightOp, ?_⟩
  ext x
  rw [NatTrans.app_sum, unop_sum]
  have := NatTrans.congr_app e (.op x)
  rw [NatTrans.app_sum] at this
  exact this

section Basis

variable {M N : ModuleCat.{0} ℚ} {α : Type} (e : M ≃ₗ[ℚ] (α →₀ ℚ))

def gen (a : α) : M := e.symm (Finsupp.single a 1)

theorem extend (v : α → N) : ∃ f : M ⟶ N, ∀ a, f (gen e a) = v a := by
  refine ⟨ModuleCat.ofHom ((Finsupp.lift _ ℚ _ v).comp e.toLinearMap), ?_⟩
  simp [gen]

theorem gen_ext {f g : M ⟶ N} (h : ∀ a, f (gen e a) = g (gen e a)) : f = g := by
  apply ModuleCat.hom_ext
  ext x
  obtain ⟨x,rfl⟩ := e.symm.surjective x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih ih' => simp [ih, ih']
  | single a r =>
    rw [show Finsupp.single a r = r • Finsupp.single a (1 : ℚ) by simp,
      map_smul, map_smul, map_smul]
    exact congrArg (r • ·) (h a)

end Basis

/-- Splitting criterion. Bases of the modules are given compatible tags.
Each tag chooses a particular reset; require that the reset preserves
existence of that tag. -/
theorem of_basis {F : C ⥤ ModuleCat.{0} ℚ} {R : I → C ⥤ C}
    (τ : ∀ i, R i ⟶ 𝟭 _)
    (α : C → Type) (e : ∀ x, F.obj x ≃ₗ[ℚ] (α x →₀ ℚ))
    {T : Type} (tag : ∀ x, α x → T)
    (inj : ∀ x, Function.Injective (tag x))
    (move : ∀ x y (f : x ⟶ y) (a : α x),
      ∃ b, tag y b = tag x a ∧ F.map f (gen (e x) a) = gen (e y) b)
    (slot : T → I)
    (reset : ∀ x (a : α x) i, slot (tag x a) = i →
      ∃ b, tag ((R i).obj x) b = tag x a) :
    Split R F := by
  classical
  choose pre hp using reset
  let img (i : I) (x : C) (a : α x) : F.obj ((R i).obj x) :=
    if h : slot (tag x a) = i then gen (e _) (pre x a i h) else 0
  choose f hf using fun i x => extend (e x) (img i x)
  have nat (i : I) (x y : C) (u : x ⟶ y) :
      F.map u ≫ f i y = f i x ≫ F.map ((R i).map u) := by
    refine gen_ext (e x) (fun a => ?_)
    obtain ⟨b, hb, h⟩ := move x y u a
    rw [ConcreteCategory.comp_apply, h, hf, ConcreteCategory.comp_apply, hf]
    dsimp [img]
    by_cases w : slot (tag x a) = i
    · have w' : slot (tag y b) = i := hb ▸ w
      rw [dite_eq_left w', dite_eq_left w]
      obtain ⟨c, hc, h⟩ := move _ _ ((R i).map u) (pre x a i w)
      rw [h, inj _ ((hp y b i w').trans (hb.trans ((hp x a i w).symm.trans hc.symm)))]
    · have w' : slot (tag y b) ≠ i := hb ▸ w
      rw [dite_eq_right w', dite_eq_right w]
      simp
  refine ⟨fun i => ⟨f i, nat i⟩, fun i => Functor.whiskerRight (τ i) F, ?_⟩
  ext x : 2
  refine gen_ext (e x) (fun a => ?_)
  rw [NatTrans.app_sum]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem (slot (tag x a)) (Finset.mem_univ _)]
  · let i := slot (tag x a)
    change F.map ((τ i).app x) (f i x (gen (e x) a)) = gen (e x) a
    rw [hf]
    unfold img
    rw [dite_eq_left (show slot (tag x a) = i from rfl)]
    obtain ⟨b,hb,h⟩ := move _ _ ((τ i).app x) (pre x a i rfl)
    rwa [inj _ (hb.trans (hp x a i rfl))] at h
  · intro i _ w
    change F.map ((τ i).app x) (f i x (gen (e x) a)) = 0
    rw [hf]
    simp [img, w.symm]

end Split
end OAI.NumberTheory.Langlands.Probe
