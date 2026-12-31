module

public import OAI.NumberTheory.Langlands.DG.VertexLin
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import OAI.NumberTheory.Langlands.Probe.KoszulSplit
public import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import Mathlib.Tactic.Linarith

/-!
# Split Koszul cubes after linear Yoneda

Generalizes the unary step-one lemmas of `KoszulSplit`. Hom out of
an early label (or into a late label) turns an integral Koszul cube
into a split cube. "Early" means no more than d steps after the initial
vertex *in the coordinate of the cube*, the steps counted here being
ordinary +1 steps, independent of the step of the cube. Indeed
expand by monomials at the final vertex; the degree bound ensures
some exponent dominates the cube step, yielding a degeneracy.

We include lemmas converting this splitting to vanishing of the total
complex determined by the cube.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

variable {ι : Type} {d : ι → ℕ}

namespace Monom

private lemma div_r {x y z : ι → ℤ} (m : Monom d x z) (n : Monom d y z)
    (b : ∀ k j, n.pow k j ≤ m.pow k j) : ∃ a : Monom d x y, a.comp n = m := by
  refine ⟨⟨m.pow - n.pow, fun k j => sub_nonneg.mpr (b k j), ?_⟩, ?_⟩
  · intro k
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, degree]
    omega
  · exact Monom.ext (sub_add_cancel _ _)

private lemma div_l {x y z : ι → ℤ} (m : Monom d x z) (n : Monom d x y)
    (b : ∀ k j, n.pow k j ≤ m.pow k j) : ∃ a : Monom d y z, n.comp a = m := by
  refine ⟨⟨m.pow - n.pow, fun k j => sub_nonneg.mpr (b k j), ?_⟩, ?_⟩
  · intro k
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, degree]
    omega
  · exact Monom.ext (add_sub_cancel _ _)

end Monom

namespace Koszul

variable (d) (x : ι → ℤ) (i : ι) {h : ℤ}

private lemma choose_coordinate {y z : ι → ℤ} (size : ((d i : ℤ)+1) * (h-1) < z i - y i)
    (m : Monom d y z) : ∃ j, h ≤ m.pow i j := by
  by_contra! bad
  have := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => show m.pow i j ≤ h-1 from by specialize bad j; omega)
  rw [m.degree] at this
  exact size.not_ge (by simpa [mul_sub] using this)

private lemma wt_reset (s : Fin (d i+1) → Bool) (a : Fin (d i+1))
    (b : Bool) {j : Fin (d i+1)} (ne : j ≠ a) :
    weight d i h (Reset.vertex a b s) j = weight d i h s j := by
  simp [weight, Reset.vertex, ne]

lemma split_out (hh : 0 ≤ h) (y : ι → ℤ) (early : y i ≤ x i + d i) :
    Split (Reset.functor false)
      (koszul d x i hh ⋙ (linearCoyoneda ℚ _).obj (.op (bundle d y))) := by
  let leg (s : Fin (d i+1) → Bool) := edge d x i hh (s := s) (t := fun _ => true) fun _ => by simp
  let z := level d x i h (fun _ => true)
  have size : ((d i : ℤ)+1) * (h-1) < z i - y i := by
    simp [z, level, weight]
    linarith
  choose slot large using choose_coordinate d i size
  refine Split.of_basis Reset.front
    (fun s => Monom d y (level d x i h s)) (fun _ => Line.coeff)
    (fun s m => m.comp (leg s)) ?_ ?_ slot ?_
  · intro s m n e
    exact Monom.ext (add_right_cancel (congrArg Monom.pow e))
  · intro s t f m
    refine ⟨m.comp (edge d x i hh (fun j => (f j).le)), ?_, (Monom.edge_comp _ _).symm⟩
    unfold leg
    rw [Monom.assoc, edge_comp]
  · intro s m a e
    apply Monom.div_r _ (leg (Reset.vertex a false s))
    intro k j
    by_cases hk : k = i
    · subst k
      by_cases hj : j = a
      · subst j
        apply le_trans _ (show h ≤ _ from e ▸ large (m.comp (leg s)))
        simp [leg, weight, Reset.vertex]
      · apply le_trans _ (show (leg s).pow i j ≤ _ from le_add_of_nonneg_left (m.nonneg i j))
        simp [leg, wt_reset d i s a false hj]
    · apply le_trans _ ((m.comp (leg s)).nonneg k j)
      simp [leg, hk]


lemma split_in (hh : 0 ≤ h) (y : ι → ℤ)
    (late : x i + (d i + 1 : ℤ) * h ≤ y i + d i) :
    Split (Reset.functor true)
      (koszul d x i hh ⋙ ((linearYoneda ℚ _).obj (bundle d y)).rightOp) := by
  let leg (s : Fin (d i+1) → Bool) := edge d x i hh (t := s) (s := fun _ => false) fun _ => by simp
  let z := level d x i h (fun _ => false)
  have size : ((d i : ℤ)+1) * (h-1) < y i - z i := by
    simp [z, level, weight]
    linarith
  choose slot large using choose_coordinate d i size
  refine Split.of_leftOp (Split.of_basis (fun i => NatTrans.op (Reset.back i))
    (fun s => Monom d (level d x i h s.unop) y) (fun _ => Line.coeff)
    (fun s m => (leg s.unop).comp m) ?_ ?_ slot ?_)
  · intro s m n e
    exact Monom.ext (add_left_cancel (congrArg Monom.pow e))
  · intro s t f m
    refine ⟨(edge d x i hh (fun j => (f.unop j).le)).comp m, ?_, (Monom.edge_comp _ _).symm⟩
    unfold leg
    rw [← Monom.assoc, edge_comp]
  · rintro ⟨s⟩ m a e
    apply Monom.div_l _ (leg (Reset.vertex a true s))
    intro k j
    by_cases hk : k = i
    · subst k
      by_cases hj : j = a
      · subst j
        apply le_trans _ (show h ≤ _ from e ▸ large ((leg s).comp m))
        simp [leg, weight, Reset.vertex]
      · apply le_trans _ (show (leg s).pow i j ≤ _ from le_add_of_nonneg_right (m.nonneg i j))
        simp [leg, wt_reset d i s a true hj]
    · apply le_trans _ (((leg s).comp m).nonneg k j)
      simp [leg, hk]

end Koszul

namespace Split

open CategoryTheory.Functor

open Cube CategoryTheory.Limits

theorem reflect {C : Type} [Category.{0} C]
    {I : Type} [Fintype I] {R : I → C ⥤ C}
    {D E : Type*} [Category* D] [Category* E] [Preadditive D] [Preadditive E]
    (H : D ⥤ E) [H.Additive] [H.Full] [H.Faithful] {X : C ⥤ D}
    (h : Split R (X ⋙ H)) : Split R X := by
  let J := (whiskeringRight C D E).obj H
  obtain ⟨f,g,t⟩ := h
  refine ⟨fun i => J.preimage (f i), fun i => J.preimage (g i), ?_⟩
  apply J.map_injective
  rw [J.map_sum]
  simp only [J.map_comp, J.map_preimage, J.map_id]
  exact t

universe u

variable {n : ℕ} {D : Type u} [Category.{0} D] [Preadditive D] [Linear ℚ D]

theorem reset_zero (X : Vtx (n+1) ⥤ D) (b : Bool) (i : Fin (n+1)) :
    IsZero (tot (Reset.functor b i ⋙ X)) := by
  obtain ⟨g,t⟩ := tri i (Reset.functor b i ⋙ X)
  let R := Reset.functor b i
  have : ∀ s, IsIso ((whiskerRight (link i) (R ⋙ X)).app s) := by
    intro s
    have e : R.obj ((faceF i false).obj s) = R.obj ((faceF i true).obj s) := by
      change Reset.vertex i b (face i false s) = Reset.vertex i b (face i true s)
      ext j
      unfold Reset.vertex
      split
      · rfl
      · exact (face_step i s).same j ‹_›

    change IsIso (X.map (R.map ((link i).app s)))
    rw [show R.map ((link i).app s) = eqToHom e from funext fun _ => Subsingleton.elim _ _]
    infer_instance
  have := NatIso.isIso_of_isIso_app (whiskerRight (link i) (R ⋙ X))
  exact (TriCat.tri.iso₁_iff (C := (cpx D).triCat) t).mp inferInstance

theorem tot_zero {X : Vtx (n+1) ⥤ D} {b}
    (h : Split (Reset.functor b) X) : IsZero (tot X) := by
  obtain ⟨f,g,t⟩ := h
  let T := totFunctor (n+1) D
  change IsZero (T.obj X)
  rw [IsZero.iff_id_eq_zero, ← T.map_id, ← t, T.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have z : IsZero (T.obj (Reset.functor b i ⋙ X)) := reset_zero ..
  rw [T.map_comp, z.eq_of_src (T.map (g i)) 0, comp_zero]

end Split
end OAI.NumberTheory.Langlands.Probe


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG

universe u

variable {A : Type} {B : Type u}

/-- Category induced on a set of letters (same Hom types). -/
structure Shadow (b : A → B) where
  letter : A

namespace Shadow

variable [Category.{0} B] {b : A → B}

instance : Category.{0} (Shadow b) where
  Hom i j := b i.letter ⟶ b j.letter
  id i := 𝟙 _
  comp f g := f ≫ g

variable [Preadditive B]

instance : Preadditive (Shadow b) where
  homGroup i j := inferInstanceAs (AddCommGroup (b i.letter ⟶ b j.letter))
  add_comp _ _ _ _ _ _ := Preadditive.add_comp ..
  comp_add _ _ _ _ _ _ := Preadditive.comp_add ..

instance [Linear ℚ B] : Linear ℚ (Shadow b) where
  homModule i j := inferInstanceAs (Module ℚ (b i.letter ⟶ b j.letter))
  smul_comp _ _ _ _ _ _ := Linear.smul_comp ..
  comp_smul _ _ _ _ _ _ := Linear.comp_smul ..

variable (b) in
abbrev inc : Shadow b ⥤ B where
  obj i := b i.letter
  map f := f

instance : (inc b).Additive where
  map_add := rfl

omit [Preadditive B] in
instance : (inc b).Full where
  map_surjective f := ⟨f,rfl⟩

omit [Preadditive B] in
instance : (inc b).Faithful where
  map_injective h := h

variable [Category.{0} A] (F : A ⥤ B)

abbrev cast : A ⥤ Shadow F.obj where
  obj i := ⟨i⟩
  map f := F.map f
  map_id i := F.map_id i
  map_comp _ _ := F.map_comp ..


instance [Preadditive A] [F.Additive] : (cast F).Additive where
  map_add := F.map_add ..

end Shadow


namespace Shadow

variable [Category.{0} B] [Preadditive B] [Linear ℚ B]

/-- ℚ-linearity on the opposite category. -/
@[instance_reducible] def linearOp : Linear ℚ Bᵒᵖ where
  homModule X Y := (opEquiv X Y).addEquiv.module ℚ
  smul_comp _ _ _ _ _ _ := Quiver.Hom.unop_inj (Linear.comp_smul ..)
  comp_smul _ _ _ _ _ _ := Quiver.Hom.unop_inj (Linear.smul_comp ..)

attribute [local instance] linearOp

def homOp (X Y : B) : (X ⟶ Y) ≃ₗ[ℚ] (Opposite.op Y ⟶ Opposite.op X) where
  toEquiv := (opEquiv ..).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Category.{0} A] [Preadditive A] [Linear ℚ A]

abbrev outward (i : A) := (linearCoyoneda ℚ A).obj (.op i)
abbrev inward (i : A) := ((linearYoneda ℚ A).obj i).rightOp

private theorem finiteHom {X Y : ModuleCat.{0} ℚ}
    (h : Module.Finite ℚ X) (k : Module.Finite ℚ Y) : Module.Finite ℚ (X ⟶ Y) :=
  Module.Finite.equiv ModuleCat.homLinearEquiv.symm

theorem proper_outward (i : A) (h : lin.Proper A) :
    lin.Proper (Shadow (outward i).obj) :=
  fun _ _ => finiteHom (h _ _) (h _ _)

theorem proper_inward (i : A) (h : lin.Proper A) :
    lin.Proper (Shadow (inward i).obj) := by
  intro x y
  have := finiteHom (X := ((inward i).obj y.letter).unop)
    (Y := ((inward i).obj x.letter).unop) (h ..) (h ..)
  exact Module.Finite.equiv (homOp (((inward i).obj y.letter).unop) (((inward i).obj x.letter).unop))



variable (i : A) (h : Function.Bijective (fun q : ℚ => q • 𝟙 i))
include h

theorem bijective_outward (j : A) :
    Function.Bijective ((outward i).map (X := i) (Y := j)) := by
  have e (f : i ⟶ j) : ((outward i).map f) (𝟙 i) = f := Category.id_comp f
  constructor
  · intro f g he
    rw [← e f, he, e]
  intro g
  refine ⟨g (𝟙 i), ?_⟩
  ext f
  obtain ⟨q, rfl⟩ := h.2 f
  erw [map_smul, map_smul, e]

theorem bijective_inward (j : A) :
    Function.Bijective ((inward i).map (X := j) (Y := i)) := by
  have e (f : j ⟶ i) : ((inward i).map f).unop (𝟙 i) = f := Category.comp_id f
  constructor
  · intro f g he
    rw [← e f, he, e]
  intro g
  refine ⟨g.unop (𝟙 i), ?_⟩
  apply Quiver.Hom.unop_inj
  ext f
  obtain ⟨q, rfl⟩ := h.2 f
  erw [map_smul, map_smul, e]

end Shadow
end OAI.NumberTheory.Langlands.Probe
