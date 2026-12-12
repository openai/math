module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Pairing
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.Algebra.Module.Rat

/-!
# The prism operator and augmentation

`Product.prism`: chain homotopy from a simplicial family of maps.
`barPrism`: in the case of a natural transformation.
`aug`: augmentation map to a complex concentrated in degree 0.
Also contraction, degree 0 and 1 of bar homology.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence

namespace Cx.Pairing

variable {I : Cx} {X : Cx} {Y : Cx} (p : Pairing I X Y)

/-- A chain homotopy by pairing with a chain. -/
def prism (c : I.E (-1)) (f g : X ⟶ₖ Y)
    (w : ∀ i x, p.f (zero_add i) (I.d (by decide) c) x = f.f i x - g.f i x) :
    Homotopy f g where
  s _ := p.f (by omega) c
  s_d {i j} h x := by
    rw [← w, p.leibniz _ (j':=j) (i':=0) (by decide) h]
    simp

@[simp] lemma prism_s (c : I.E (-1)) (f g : X ⟶ₖ Y) (w) (i : ℤ) :
    (p.prism c f g w).s i = p.f (by omega) c := rfl

end Cx.Pairing

namespace SC
open Cx hiding single
open Simplicial

variable {i : ℤ}

namespace Product

variable {I : SSet} {X Y : SSet.{u}} (p : Product I X Y)

/-- Specialize a simplicial product at a vertex. -/
def specialize (x : I _⦋0⦌) : X ⟶ Y where
  app n := ↾fun y => p.app (I.map (collapse n.unop.len).op x) y
  naturality m n f := ConcreteCategory.hom_ext _ _ fun y => by
    change p.app _ _ = Y.map f (p.app _ _)
    rw [natural]
    congr 1
    rw [← comp_collapse f.unop, op_comp, I.map_comp]
    rfl

variable (A : Type*) [AddCommGroup A]

lemma pair_z_vertex (x : I _⦋0⦌) (c : (chain A X).E i) :
    (p.pair AddMonoidHom.smul).f (zero_add i) (single I (by decide) x (1:ℤ)) c =
      (chainMap A (p.specialize x)).f i c :=
  p.pair_vertex_left x (1:ℤ) _ (fun _ _ => rfl) _ (one_smul ℤ) c

/-- The prism operator for a family and edge in the parameter space. -/
def prism (t : I _⦋1⦌) :
    Homotopy (chainMap A (p.specialize (I.δ 0 t))) (chainMap A (p.specialize (I.δ 1 t))) :=
  (p.pair AddMonoidHom.smul).prism (single I (i := -1) (by decide) t (1:ℤ)) _ _ fun i c => by
    rw [d_single_one, map_sub, AddMonoidHom.sub_apply, pair_z_vertex, pair_z_vertex]

lemma prism_s (t : I _⦋1⦌) :
    (p.prism A t).s i =
      (p.pair AddMonoidHom.smul).f (by omega) (single I (i := -1) (by decide) t (1:ℤ)) := rfl

variable {A}

lemma prism_single (t : I _⦋1⦌) {n : ℕ} (h : -(n:ℤ)=i) (x : X _⦋n⦌) (a : A) :
    (p.prism A t).s i (single X h x a) =
      sh (Nat.add_comm 1 n) (fun α β =>
        single Y (by omega) (p.app (I.map α.op t) (X.map β.op x)) a) := by
  rw [prism_s, pair_single _ _ _ _ _ (Nat.add_comm 1 n)]
  simp

lemma prism_natural {I' : SSet} {X' Y' : SSet.{u}} (p' : Product I' X' Y')
    (t : I _⦋1⦌) (t' : I' _⦋1⦌) (f : X ⟶ X') (g : Y ⟶ Y')
    (w : ∀ n (α : ⦋n⦌ ⟶ ⦋1⦌) (x : X _⦋n⦌),
      g.app _ (p.app (I.map α.op t) x) = p'.app (I'.map α.op t') (f.app _ x))
    (c : (chain A X).E i) :
    (chainMap A g).f _ ((p.prism A t).s i c) =
      (p'.prism A t').s i ((chainMap A f).f i c) := by
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single =>
    rw [chainMap_single, prism_single, prism_single, map_sh]
    simp only [chainMap_single, w, NatTrans.naturality_apply]

lemma prism_linear (t : I _⦋1⦌) (R : Type*) [Ring R] [Module R A] :
    (p.prism A t).Linear R :=
  fun _ _ _ => p.pair_right AddMonoidHom.smul R
    (fun r (n : ℤ) (a : A) => smul_comm n r a) _ _ _ _

lemma prism_coeff (t : I _⦋1⦌) {B : Type*} [AddCommGroup B] (f : A →+ B)
    (c : (chain A X).E i) :
    (chainCoeff Y f).f _ ((p.prism A t).s i c) =
      (p.prism B t).s i ((chainCoeff X f).f i c) := by
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single =>
    rw [chainCoeff_single, prism_single, prism_single, map_sh]
    simp only [chainCoeff_single]

end Product

section Nerve
open CategoryTheory.Functor

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  {F G : C ⥤ D}

def eval (C D : Type u) [Category.{v} C] [Category.{v} D] :
    (C ⥤ D) × C ⥤ D :=
  uncurry.obj (𝟭 (C ⥤ D))

lemma eval_at (F : C ⥤ D) : CategoryTheory.Prod.sectR F C ⋙ eval C D = F := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => ?_)
  exact heq_of_eq (Category.id_comp _)

lemma eval_specialize (F : C ⥤ D) :
    (nerveProduct (eval C D)).specialize (ComposableArrows.mk₀ F) = nerveMap F :=
  congrArg nerveMap (eval_at F)

variable (A : Type*) [AddCommGroup A]

def nervePrism (η : F ⟶ G) :
    Homotopy (chainMap A (nerveMap G)) (chainMap A (nerveMap F)) where
  s := ((nerveProduct (eval C D)).prism A (ComposableArrows.mk₁ η)).s
  s_d h x := by
    have g : (nerve _).δ (n:=0) 0 (ComposableArrows.mk₁ η) = ComposableArrows.mk₀ G :=
      ComposableArrows.ext₀ rfl
    have f : (nerve _).δ (n:=0) 1 (ComposableArrows.mk₁ η) = ComposableArrows.mk₀ F :=
      ComposableArrows.ext₀ rfl
    rw [Homotopy.s_d]
    simp only [g,f,eval_specialize]


variable {A}

lemma Product.prism_maps {I I' : SSet.{w}} {X Y X' Y' : SSet.{u}}
    (p : Product I X Y) (p' : Product I' X' Y')
    (a : I ⟶ I') (f : X ⟶ X') (g : Y ⟶ Y')
    (h : ∀ u t x, g.app u (p.app t x) = p'.app (a.app u t) (f.app u x))
    (t : I _⦋1⦌) (t' : I' _⦋1⦌) (ht : a.app _ t = t')
    (c : (chain A X).E i) :
    (chainMap A g).f _ ((p.prism A t).s i c) =
      (p'.prism A t').s i ((chainMap A f).f i c) :=
  p.prism_natural p' t t' f g
    (fun _ _ _ => by rw [h, a.naturality_apply, ht]) c

lemma nervePrism_right (η : F ⟶ G) (R : D ⥤ E) (c : (chain A (nerve C)).E i) :
    (nervePrism A (whiskerRight η R)).s i c =
      (chainMap A (nerveMap R)).f _ ((nervePrism A η).s i c) := by
  let r := (whiskeringRight C D E).obj R
  have e : eval C D ⋙ R = r.prod (𝟭 C) ⋙ eval C E :=
    CategoryTheory.Functor.hext (fun _ => rfl) (fun _ _ _ => heq_of_eq (R.map_comp ..))
  have h := (nerveProduct (eval C D)).prism_maps (nerveProduct (eval C E))
    (nerveMap r) (𝟙 _) (nerveMap R)
    (fun _ t x => congrArg (fun a => (nerveProduct a).app t x) e)
    _ _ (nerveMap_app_mk₁ _ η) c
  rw [chainMap_id] at h
  exact h.symm

lemma nervePrism_left (L : E ⥤ C) (η : F ⟶ G) (c : (chain A (nerve E)).E i) :
    (nervePrism A (whiskerLeft L η)).s i c =
      (nervePrism A η).s i ((chainMap A (nerveMap L)).f i c) := by
  let l := (whiskeringLeft E C D).obj L
  have h := (nerveProduct (eval E D)).prism_natural (nerveProduct (eval C D))
    (ComposableArrows.mk₁ (l.map η)) (ComposableArrows.mk₁ η)
    (nerveMap L) (𝟙 _)
    (fun n α x => by erw [← nerveMap_app_mk₁, ← (nerveMap l).naturality_apply]; rfl) c
  rw [chainMap_id] at h
  exact h

lemma nervePrism_linear (η : F ⟶ G) (R : Type*) [Ring R] [Module R A] :
    (nervePrism A η).Linear R :=
  -- Eta expanded to avoid defeq comparison of distinct maps.
  fun i t x =>
  (nerveProduct (eval C D)).prism_linear (ComposableArrows.mk₁ η) R i t x

/-- The prism operator in the bar complex. Homotopy s with
`sd+ds = barMap G - barMap F`. -/
abbrev barPrism (η : F ⟶ G) : Homotopy (barMap G) (barMap F) :=
  nervePrism ℚ η

lemma barPrism_right (η : F ⟶ G) (R : D ⥤ E) (c : (bar C).E i) :
    (barPrism (whiskerRight η R)).s i c = (barMap R).f _ ((barPrism η).s i c) :=
  nervePrism_right ..

lemma barPrism_left (L : E ⥤ C) (η : F ⟶ G) (c : (bar E).E i) :
    (barPrism (whiskerLeft L η)).s i c = (barPrism η).s i ((barMap L).f i c) :=
  nervePrism_left ..

lemma barPrism_congr {F' G' : C ⥤ D} (η : F ⟶ G) (η' : F' ⟶ G')
    (e : F = F') (e' : G = G')
    (h : η ≫ eqToHom e' = eqToHom e ≫ η') :
    (barPrism η).s i = (barPrism η').s i := by
  subst F' G'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  cases h; rfl

lemma barMap_H_nat (η : F ⟶ G) (i : ℤ) : (barMap F).H i = (barMap G).H i :=
  ((barPrism η).H_eq i).symm

variable {T : Type*} [Category* T] {x y : T}

lemma barPrism_uncurry (W : T ⥤ C ⥤ D) (f : x ⟶ y) (c : (bar C).E i) :
    (barPrism (W.map f)).s i c =
      (barPair (uncurry.obj W)).f (by omega) (edge f) c := by
  change ((nerveProduct (eval C D)).prism ℚ _).s i c = _
  induction c using chain_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single n =>
    erw [Product.prism_single, edge, barPair, Product.over, Product.pair_single _ _ _ _ _ (Nat.add_comm 1 n)]
    simp only [AddMonoidHom.mul_apply, one_mul]
    have h : ComposableArrows.mk₁ (W.map f) = ComposableArrows.mk₁ f ⋙ W :=
      ComposableArrows.ext₁ rfl rfl (by change W.map f = 𝟙 _ ≫ W.map f ≫ 𝟙 _; simp)
    rw [h]
    rfl

lemma barPrism_pair (W : T × C ⥤ D) (f : x ⟶ y) (c : (bar C).E i) :
    (barPrism ((curry.obj W).map f)).s i c =
      (barPair W).f (by omega) (edge f) c := by
  rw [barPrism_uncurry, uncurry_obj_curry_obj]

lemma barPrism_eval (η : F ⟶ G) (c : (bar C).E i) :
    (barPrism η).s i c =
      (barPair (eval C D)).f (by omega) (edge η) c :=
  barPrism_uncurry (𝟭 _) η c

lemma barPrism_vertex (η : F ⟶ G) (x : C) :
    (barPrism η).s 0 (vertex x) = edge (η.app x) := by
  rw [barPrism_eval]
  -- barPair_vertex_right requires aligned universes; direct
  erw [edge, vertex, edge, barPair, Product.over, Product.pair_single _ _ _ _ _ (Nat.add_zero 1),
    sh_zero_right, op_id, (nerve _).map_id]
  have h : (nerveProduct (eval C D)).app (u := Opposite.op ⦋1⦌) (ComposableArrows.mk₁ η)
      ((nerve C).map (collapse 1).op (ComposableArrows.mk₀ x)) =
      ComposableArrows.mk₁ (η.app x) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change η.app x ≫ G.map (𝟙 x) = 𝟙 _ ≫ η.app x ≫ 𝟙 _
    simp
  erw [ConcreteCategory.id_apply, h, AddMonoidHom.mul_apply, one_mul]

lemma qiso_of_inverse {X : Cx} {Y : Cx} (f : X ⟶ₖ Y) (g : Y ⟶ₖ X)
    (h : ∀ i, (g.comp f).H i = AddMonoidHom.id _)
    (k : ∀ i, (f.comp g).H i = AddMonoidHom.id _) :
    f.Qiso := by
  intro i
  simp only [Hom.comp_H] at h k
  exact ⟨Function.LeftInverse.injective (g := g.H i) (DFunLike.congr_fun (h i)),
    fun y => ⟨_, DFunLike.congr_fun (k i) y⟩⟩

lemma barMap_qiso_of_unit {R : D ⥤ C} (η : 𝟭 C ⟶ F ⋙ R) (ε : R ⋙ F ⟶ 𝟭 D) :
    (barMap F).Qiso :=
  qiso_of_inverse _ (barMap R)
    (fun _ => by rw [← barMap_comp, ← barMap_H_nat η, barMap_id, Hom.id_H])
    (fun _ => by rw [← barMap_comp, barMap_H_nat ε, barMap_id, Hom.id_H])

lemma barMap_qiso (F : C ⥤ D) [F.IsEquivalence] : (barMap F).Qiso :=
  barMap_qiso_of_unit F.asEquivalence.unit F.asEquivalence.counit

end Nerve


section Eval

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
  {X : SSet} {m n : ℕ}

/-- Fixed-degree form of chain induction. -/
@[elab_as_elim]
lemma chain_induction_at (hi : -(n:ℤ)=i)
    {P : (chain A X).E i → Prop} (c : (chain A X).E i)
    (zero : P 0)
    (add : ∀ c d, P c → P d → P (c+d))
    (single : ∀ x a, P (single X hi x a)) : P c := by
  induction c using chain_induction with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | single m =>
    obtain rfl : m = n := by omega
    exact single _ _

variable (hi : -(n:ℤ)=i) (w : X _⦋n⦌ → A →+ B)

def evalSimplex : (chain A X).E i →+ B :=
  (atomDesc X w).comp (place _ hi).symm.toAddMonoidHom

@[simp] lemma evalSimplex_single (x : X _⦋n⦌) (a : A) :
    evalSimplex hi w (single X hi x a) = w x a := by
  rw [evalSimplex, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
      ← place_atom, AddEquiv.symm_apply_apply, atomDesc_atom]

def Cocycle : Prop := ∀ x : X _⦋n+1⦌, ∀ a : A,
  ∑ k : Fin (n+2), sign k.val • w (X.δ k x) a = 0

variable (hw : Cocycle w)

include hw in
lemma evalSimplex_bdry (c : (chain A X).E i) (h : (chain A X).Bdry c) :
    evalSimplex hi w c = 0 := by
  obtain ⟨c, rfl⟩ := h
  induction c using chain_induction_at (n := n+1) (i := i-1) (by omega) with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single => simp only [d_single, map_sum, map_zsmul, evalSimplex_single]; apply hw

def mapCocycle : chain A X ⟶ₖ Cx.single i B :=
  single.lift _ (evalSimplex_bdry hi w hw)

@[simp] lemma mapCocycle_single (x : X _⦋n⦌) (a : A) :
    (mapCocycle hi w hw).f i (single X hi x a) = single.mk i (w x a) := by
  simp [mapCocycle]

def evalCocycle : (chain A X).H i →+ B :=
  (single.HEquiv _ _).toAddMonoidHom.comp ((mapCocycle hi w hw).H i)

@[simp] lemma evalCocycle_cl {c : (chain A X).E i} (hc : (chain A X).Cycle c) :
    evalCocycle hi w hw ((chain A X).cl c) = evalSimplex hi w c := by
  simp [evalCocycle, hc, mapCocycle]

lemma cocycle_zero (u : X _⦋0⦌ → A →+ B)
    (h : ∀ x : X _⦋1⦌, u (X.δ 1 x) = u (X.δ 0 x)) : Cocycle u := by
  intro x a; rw [Fin.sum_univ_two, h]; simp

end Eval

section Aug

variable (A : Type*) [AddCommGroup A] (X : SSet.{u})

/-- Augmentation map from simplicial chains. -/
def aug : chain A X ⟶ₖ Cx.single 0 A :=
  mapCocycle (by decide) (fun _ => AddMonoidHom.id _) (cocycle_zero _ (fun _ => rfl))

@[simp]
lemma aug_single (x : X _⦋0⦌) (a : A) :
    (aug A X).f 0 (single X (by decide) x a) = single.mk 0 a := by
  rw [aug, mapCocycle_single]; rfl

lemma to_single_ext {B : Type*} [AddCommGroup B] {n : ℕ}
    (hi : -(n:ℤ)=i) {f g : chain A X ⟶ₖ Cx.single i B}
    (h : ∀ x a, f.f i (single X hi x a) = g.f i (single X hi x a)) :
    f = g := by
  apply single.lift_ext
  intro c
  induction c using chain_induction_at hi with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | single => rw [h]

variable {X} {Y : SSet.{u}}

@[simp]
lemma aug_map (f : X ⟶ Y) :
    (aug A Y).comp (chainMap A f) = aug A X :=
  to_single_ext _ _ (n:=0) (by decide) (fun _ _ => by simp)

/-- Include chains from a vertex. -/
def atVertex (x : X _⦋0⦌) : Cx.single 0 A ⟶ₖ chain A X :=
  single.desc (single X (by decide) x) (fun _ => cycle_chain_zero _)

@[simp] lemma atVertex_mk (x : X _⦋0⦌) (a : A) :
    (atVertex A x).f 0 (single.mk 0 a) = single X (by decide) x a := by
  simp [atVertex]

lemma map_atVertex (f : X ⟶ Y) (x : X _⦋0⦌) :
    (chainMap A f).comp (atVertex A x) = atVertex A (f.app _ x) :=
  single.desc_ext (fun _ => by simp)

@[simp] lemma aug_atVertex (x : X _⦋0⦌) :
    (aug A X).comp (atVertex A x) = Hom.id _ :=
  single.desc_ext (fun _ => by simp)

variable (R : Type*) [Ring R] [Module R A]

lemma atVertex_linear (x : X _⦋0⦌) : (atVertex A x).Linear R := by
  intro j r a
  by_cases h : j = 0
  · subst j
    simp [atVertex, single_smul]
  · rw [(single.subsingleton h).allEq a 0]; simp

lemma aug_linear : (aug A X).Linear R := by
  intro j r c
  by_cases h : j = 0
  · subst j
    induction c using chain_induction_at (n:=0) (i:=0) (by decide) with
    | zero => simp
    | add _ _ h h' => simp [smul_add,h,h']
    | single =>
      rw [← single_smul, aug_single, aug_single]
      ext; simp
  · exact (single.subsingleton h).allEq ..

variable {A} {B : Type*} [AddCommGroup B]

lemma aug_coeff (f : A →+ B) :
    (aug B X).comp (chainCoeff X f) = (single.map 0 f).comp (aug A X) :=
  to_single_ext _ _ (n:=0) (by decide) (fun _ _ => by simp)

lemma coeff_atVertex (f : A →+ B) (x : X _⦋0⦌) :
    (chainCoeff X f).comp (atVertex A x) =
      (atVertex B x).comp (single.map 0 f) :=
  single.desc_ext (fun _ => by simp)

variable {Z : SSet} {C : Type*} [AddCommGroup C]

lemma Product.aug {Y : SSet} (p : Product X Y Z) (m : A →+ B →+ C) :
    (p.pair m).Maps (single.pairing (by decide) m) (aug A X) (aug B Y) (aug C Z) := by
  intro i j k h c d
  by_cases hk : k = 0
  · subst hk
    by_cases hi : 0 < i
    · rw [(chain_isLE _ _ _ hi).allEq c 0]; simp
    by_cases hj : 0 < j
    · rw [(chain_isLE _ _ _ hj).allEq d 0]; simp
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    induction c using chain_induction_at (n:=0) (i:=0) (by decide) with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | single =>
      induction d using chain_induction_at (n:=0) (i:=0) (by decide) with
      | zero => simp
      | add _ _ h h' => simp [h,h']
      | single =>
        rw [p.pair_single _ _ _ _ (Nat.zero_add _), sh_zero_left]
        ext
        simp
  · exact (single.subsingleton hk).allEq ..

end Aug

section Homotopy

variable {A : Type*} [AddCommGroup A]
  {X : SSet} {Y : Cx} (f g : chain A X ⟶ₖ Y)
  (s : ∀ {n : ℕ} {j : ℤ}, -(n:ℤ)-1=j → X _⦋n⦌ → A →+ Y.E j)

def chainHomotopy
    (base : ∀ (x : X _⦋0⦌) (a : A),
      Y.d (by decide) (s rfl x a) =
        f.f 0 (single X (by decide) x a) - g.f 0 (single X (by decide) x a))
    (step : ∀ n (x : X _⦋n+1⦌) (a : A),
      Y.d (by omega) (s rfl x a) +
        ∑ k : Fin (n+2), sign k.val • s (by omega) (X.δ k x) a =
          f.f _ (single X rfl x a) - g.f _ (single X rfl x a)) :
    Homotopy f g where
  s _ := singleDesc _ (fun _ => s (by omega))
  s_d {i j} h c := by
    induction c using chain_induction with
    | zero => simp
    | add _ _ h h' => simp only [map_add,map_sub,h,h']; rw [add_sub_add_comm, add_sub_add_comm]
    | single n hi x a =>
      subst i
      apply (bijective_reindex (X:=Y) (show j-1 = -(n:ℤ) by omega)).injective
      rw [map_sub, reindex_reindex, reindex_refl, reindex_d, singleDesc_single]
      cases n with
      | zero =>
        rw [(chain_isLE A X j (by omega)).allEq ((chain A X).d h _) 0, map_zero, map_zero]
        exact (sub_eq_zero.mpr (base x a).symm).symm
      | succ n =>
        rw [← step, add_sub_cancel_left, d_single]
        simp only [map_sum, map_zsmul, singleDesc_single]
        have aux {k l : ℤ} (h : k=l) (hk : -(n:ℤ)-1=k) (z : X _⦋n⦌) :
            Y.reindex h (s hk z a) = s (by omega) z a := by subst l; rfl
        simp only [aux]

@[simp] lemma chainHomotopy_single (base step) {n : ℕ} (h : -(n:ℤ)=i) (x : X _⦋n⦌) (a : A) :
    (chainHomotopy f g s base step).s i (single X h x a) = s (by omega) x a :=
  singleDesc_single ..

end Homotopy

section Contraction

variable (A : Type*) [AddCommGroup A] {X Y : SSet.{u}}

def coneHomotopy (f : X ⟶ Y) (y : Y _⦋0⦌)
    (c : ∀ n : ℕ, X _⦋n⦌ → Y _⦋n+1⦌)
    (head : ∀ n x, Y.δ 0 (c n x) = f.app _ x)
    (base : ∀ x, Y.δ 1 (c 0 x) = y)
    (step : ∀ n (j : Fin (n+2)) x, Y.δ j.succ (c (n+1) x) = c n (X.δ j x)) :
    Homotopy (chainMap A f) ((atVertex A y).comp (aug A X)) := by
  refine chainHomotopy _ _ (fun _ x => single Y (by omega) (c _ x)) ?_ ?_
  · intro x a
    rw [d_single, Fin.sum_univ_two, head, base, chainMap_single]
    simp [sub_eq_add_neg]
  · intro n x a
    rw [chainMap_single, Hom.comp_f, AddMonoidHom.comp_apply,
      (single.subsingleton (by omega : -((n+1:ℕ):ℤ) ≠ 0)).allEq ((aug A X).f _ _) 0,
      map_zero, sub_zero]
    rw [d_single, Fin.sum_univ_succ, head]
    simp only [Fin.val_zero, Fin.val_succ, step, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, sign_zero, one_smul, sign_add, sign_one, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]

@[simp] lemma coneHomotopy_single (f : X ⟶ Y) (y : Y _⦋0⦌) (c head base step)
    {n : ℕ} (h : -(n:ℤ)=i) (x : X _⦋n⦌) (a : A) :
    (coneHomotopy A f y c head base step).s i (single X h x a) =
      single Y (by omega) (c n x) a := by
  rw [coneHomotopy, chainHomotopy_single]

def constSimplex (y : Y _⦋0⦌) (n : ℕ) : Y _⦋n⦌ :=
  Y.map (collapse n).op y

@[simp] lemma constSimplex_zero (y : Y _⦋0⦌) : constSimplex y 0 = y := by
  rw [constSimplex, show collapse 0 = 𝟙 _ from Subsingleton.elim .., op_id, Y.map_id]
  rfl

@[simp] lemma δ_constSimplex (y : Y _⦋0⦌) {n : ℕ} (j : Fin (n+2)) :
    Y.δ j (constSimplex y (n+1)) = constSimplex y n := by
  rw [constSimplex, constSimplex, SimplicialObject.δ, ← ConcreteCategory.comp_apply,
    ← Y.map_comp, ← op_comp, comp_collapse]

def constHomotopy (X : SSet.{u}) (y : Y _⦋0⦌) :
    Homotopy (chainMap A (SSet.const y)) ((atVertex A y).comp (aug A X)) :=
  coneHomotopy A _ _ (fun _ _ => constSimplex y _)
    (fun _ _ => by rw [δ_constSimplex]; rfl)
    (by simp) (by simp)

lemma aug_qiso (x : X _⦋0⦌)
    (h : ∀ i, (chainMap A (SSet.const (X:=X) x)).H i = AddMonoidHom.id _) :
    (aug A X).Qiso :=
  qiso_of_inverse _ (atVertex A x) (fun i => by rw [← (constHomotopy A X x).H_eq, h])
    (fun i => by rw [aug_atVertex, Hom.id_H])

variable {C : Type u} [Category.{v} C]

lemma nerveMap_const (D : Type u) [Category.{v} D] (x : C) :
    nerveMap ((Functor.const D).obj x) =
      SSet.const (ComposableArrows.mk₀ x) :=
  rfl

def nerveContract (x : C)
    (h : Homotopy (chainMap A (nerveMap (𝟭 C))) (chainMap A (nerveMap ((Functor.const C).obj x)))) :
    Homotopy (Hom.id _) ((atVertex A (X := nerve C) (ComposableArrows.mk₀ x)).comp
      (aug A (nerve C))) :=
  (Homotopy.ofEq (show Hom.id _ = chainMap A (nerveMap (𝟭 C)) from
    (chainMap_id A).symm)).trans (h.trans (constHomotopy A (nerve C) (Y := nerve C) (ComposableArrows.mk₀ x)))

/-- Contraction witness. -/
abbrev Contraction (x : X _⦋0⦌) :=
  Homotopy (Hom.id _) ((atVertex A x).comp (aug A X))

variable {A}

lemma Contraction.aug_qiso {x : X _⦋0⦌} (h : Contraction A x) : (aug A X).Qiso :=
  qiso_of_inverse _ (atVertex A x) (fun i => by rw [← h.H_eq, Hom.id_H])
    (fun i => by rw [aug_atVertex, Hom.id_H])

variable (A)

def initialContract {x : C} (h : Limits.IsInitial x) :
    Contraction A (X := nerve C) (ComposableArrows.mk₀ x) :=
  nerveContract A x (nervePrism A {
    app y := h.to y
    naturality _ _ _ := h.hom_ext _ _ })

def terminalContract {x : C} (h : Limits.IsTerminal x) :
    Contraction A (X := nerve C) (ComposableArrows.mk₀ x) :=
  nerveContract A x (nervePrism A {
    app y := h.from y
    naturality _ _ _ := h.hom_ext _ _ }).symm

end Contraction

section HZero

variable {C : Type*} [Category* C]

/-- Degree-zero homology of a nerve is generated by points. -/
@[elab_as_elim] lemma point_induction {P : (bar C).H 0 → Prop} (x : (bar C).H 0)
    (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (point : ∀ (x : C) (r : ℚ), P (r • point x)) :
    P x := by
  obtain ⟨c,-,rfl⟩ := Cx.cl_surj x
  induction c using chain_induction_at (n:=0) (i:=0) (by decide) with
  | zero => rwa [Cx.cl_zero]
  | add _ _ h h' =>
    rw [Cx.cl_add (cycle_chain_zero _) (cycle_chain_zero _)]
    exact add _ _ h h'
  | single x r =>
    obtain ⟨x,rfl⟩ := ComposableArrows.mk₀_surjective x
    erw [show r = r • (1:ℚ) by simp, single_smul, Cx.cl_smul _ (cycle_chain_zero _)]
    exact point x r

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

lemma point_ext {F : Type*} [FunLike F ((bar C).H 0) V] [AddMonoidHomClass F ((bar C).H 0) V]
    {f g : F} (h : ∀ x : C, f (point x) = g (point x)) : f = g := by
  apply DFunLike.ext
  intro x
  induction x using point_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | point => rw [map_rat_smul, map_rat_smul, h]

variable (f : C → V) (h : ∀ ⦃x y : C⦄, (x ⟶ y) → f x = f y)

/-- Descend a locally constant function. -/
def pointDesc : (bar C).H 0 →+ V :=
  evalCocycle (n:=0) (by decide)
    (fun x => AddMonoidHom.smul.flip (f (x.obj 0)))
    (cocycle_zero _ fun x => congrArg _ (h (ComposableArrows.hom x)))

@[simp] lemma pointDesc_point (x : C) :
    pointDesc f h (point x) = f x := by
  erw [pointDesc, point, evalCocycle_cl _ _ _ (cycle_vertex _), vertex, evalSimplex_single]
  exact one_smul ℚ _

end HZero

section HOne

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {x y z : C}

def triangle (f : x ⟶ y) (g : y ⟶ z) : (bar C).E (-2) :=
  single (nerve C) (n:=2) (by decide) (ComposableArrows.mk₂ f g) 1

lemma d_triangle (f : x ⟶ y) (g : y ⟶ z) :
    (bar C).d (by decide) (triangle f g) = edge g - edge (f ≫ g) + edge f := by
  erw [triangle, d_single (n:=1), Fin.sum_univ_three]
  simp
  rw [nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq,
    show sign 2 = 1 by decide, one_smul, ← sub_eq_add_neg]
  rfl

def edgeClass (f : x ⟶ x) : (bar C).H (-1) :=
  (bar C).cl (edge f)

@[simp] lemma barMap_edgeClass (F : C ⥤ D) (f : x ⟶ x) :
    (barMap F).H _ (edgeClass f) = edgeClass (F.map f) := by
  simp [edgeClass]

lemma edgeClass_comp (f g : x ⟶ x) :
    edgeClass (f ≫ g) = edgeClass f + edgeClass g := by
  symm
  rw [edgeClass, edgeClass, edgeClass, ← Cx.cl_add (cycle_edge f) (cycle_edge g),
    Cx.cl_eq_cl ((cycle_edge f).add (cycle_edge g)) (cycle_edge _), add_sub_assoc,
    add_comm (edge f), ← d_triangle]
  exact bdry_d ..

@[simp] lemma edgeClass_id (x : C) : edgeClass (𝟙 x) = 0 := by
  simpa using (edgeClass_comp (𝟙 x) (𝟙 x)).symm

lemma edgeClass_natural (f : x ⟶ x) (g : y ⟶ y) (a : x ⟶ y)
    (h : f ≫ a = a ≫ g) : edgeClass f = edgeClass g := by
  rw [edgeClass, edgeClass, Cx.cl_eq_cl (cycle_edge f) (cycle_edge g)]
  rw [bdry_iff (i := -2) (by decide)]
  refine ⟨triangle f a - triangle a g, ?_⟩
  rw [map_sub, d_triangle, d_triangle, h]
  rw [sub_add_eq_add_sub (edge g), add_comm (edge g), add_sub_right_comm (edge a) (edge g),
    add_sub_add_left_eq_sub]

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (f : ∀ ⦃x y : C⦄, (x ⟶ y) → V)
  (h : ∀ ⦃x y z : C⦄ (a : x ⟶ y) (b : y ⟶ z), f (a ≫ b) = f a + f b)

def edgeClassDesc : (bar C).H (-1) →+ V :=
  evalCocycle (n:=1) (by decide)
    (fun x => AddMonoidHom.smul.flip (f (ComposableArrows.hom x))) (by
      intro t r
      obtain ⟨_,_,_,a,b,rfl⟩ := ComposableArrows.mk₂_surjective t
      rw [Fin.sum_univ_three, nerve.δ₀_mk₂_eq, nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq]
      simp
      change r • f b + -(r • f (a ≫ b)) + sign 2 • (r • f a) = 0
      rw [h, smul_add, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add,
        show sign 2 = 1 by decide, one_smul, neg_add_cancel])

@[simp] lemma edgeClassDesc_edgeClass (a : x ⟶ x) :
    edgeClassDesc f h (edgeClass a) = f a := by
  erw [edgeClassDesc, edgeClass, evalCocycle_cl _ _ _ (cycle_edge _), edge, evalSimplex_single]
  exact one_smul ℚ _

@[elab_as_elim] lemma edgeClass_induction_single [Subsingleton C] (x : C)
    {P : (bar C).H (-1) → Prop} (z : (bar C).H (-1))
    (zero : P 0)
    (add : ∀ z w, P z → P w → P (z+w))
    (edgeClass : ∀ (a : x ⟶ x) (r : ℚ), P (r • edgeClass a)) :
    P z := by
  obtain ⟨c,-,rfl⟩ := Cx.cl_surj z
  suffices (bar C).Cycle c ∧ P ((bar C).cl c) from this.2
  induction c using chain_induction_at (n:=1) (i:=-1) (by decide) with
  | zero => simp [zero]
  | add _ _ h h' =>
    rw [Cx.cl_add h.1 h'.1]
    exact ⟨h.1.add h'.1, add _ _ h.2 h'.2⟩
  | single t r =>
    obtain ⟨u,v,a,rfl⟩ := ComposableArrows.mk₁_surjective t
    obtain rfl : x = u := Subsingleton.elim ..
    obtain rfl : x = v := Subsingleton.elim ..
    erw [show r = r • (1:ℚ) by simp, single_smul, ← edge, Cx.cl_smul _ (cycle_edge _)]
    exact ⟨(cycle_edge a).smul r, edgeClass a r⟩

end HOne

end SC
end OAI.NumberTheory.Transcendence
