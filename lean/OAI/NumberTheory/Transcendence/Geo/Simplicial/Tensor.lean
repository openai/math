module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.EZ
public import OAI.NumberTheory.Transcendence.Geo.Cx.Tensor

/-!
# Eilenberg-Zilber for tensor products

`SPair.IsTensor`: exhibits the degreewise tensor product of simplicial
modules. Then shuffle gives a quasi-isomorphism out of the tensor
product of chain complexes. In particular, Künneth's formula over a
field: `SPair.IsTensor.kunneth`. Applied to simplicial sets:
`cross_kunneth`, and `barCross_kunneth` on bar chains of categories.
-/

@[expose] public section

noncomputable section
open CategoryTheory Simplicial Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.SC
open Cx

variable {a b n : ℕ} {i j k : ℤ}

/-- Mixed-universe map of simplicial abelian groups. -/
@[ext]
structure SAHom (X : SimplicialObject AddCommGrpCat)
    (Y : SimplicialObject AddCommGrpCat) where
  app (d) : X.obj d →+ Y.obj d
  natural {d e} (f : d ⟶ e) (x) : app _ (X.map f x) = Y.map f (app _ x)

universe u v w
variable (R : Type*) [CommRing R]

variable {X : SimplicialObject AddCommGrpCat.{u}}
  {Y : SimplicialObject AddCommGrpCat.{v}}
  {Z : SimplicialObject AddCommGrpCat.{w}}

namespace SAHom
variable (f : SAHom X Y)

def id (X : SimplicialObject AddCommGrpCat) : SAHom X X where
  app _ := .id _
  natural _ _ := rfl

def comp (g : SAHom Y Z) (f : SAHom X Y) : SAHom X Z where
  app d := (g.app d).comp (f.app d)
  natural _ _ := by simp [natural]

def chain : simpCx X ⟶ₖ simpCx Y :=
  simpDesc X (fun h => (place Y h).toAddMonoidHom.comp (f.app _))
    (fun _ => (simpCx_isLE _ _ (by decide)).allEq ..) (by
      intro n x
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, comp_apply]
      rw [d_place, boundary_apply, boundary_apply]
      simp [SimplicialObject.δ, natural])

@[simp] lemma chain_place (h : -(n:ℤ)=i) (x : X _⦋n⦌) :
    f.chain.f i (place X h x) = place Y h (f.app _ x) := by
  rw [chain, simpDesc_place]; rfl

lemma qiso (hb : ∀ d, Bijective (f.app d)) : f.chain.Qiso := by
  apply Hom.qiso_of_bijective
  intro i
  rcases neg_nat_or_pos i with ⟨n,h⟩|h
  · refine (Bijective.of_comp_iff _ (place X h).bijective).mp ?_
    have e : f.chain.f i ∘ place X h = place Y h ∘ f.app _ := funext (f.chain_place h)
    rw [e]
    exact (place Y h).bijective.comp (hb _)
  · exact ⟨fun _ _ _ => (simpCx_isLE X i h).allEq ..,
      fun _ => ⟨0, (simpCx_isLE Y i h).allEq ..⟩⟩

lemma chain_id : (id X).chain = .id _ := simp_ext _ fun _ _ => by rw [chain_place]; rfl

lemma chain_comp (g : SAHom Y Z) :
    (g.comp f).chain = g.chain.comp f.chain := simp_ext _ fun _ _ => by simp [comp]

variable {Y' : SimplicialObject AddCommGrpCat.{u}}

def of (η : X ⟶ Y') : SAHom X Y' where
  app d := (η.app d).hom
  natural _ _ := NatTrans.naturality_apply ..

lemma chain_of (η : X ⟶ Y') :
    (of η).chain = simpMap η := simp_ext _ fun _ _ => by rw [chain_place, simpMap_place]; rfl

end SAHom

section

variable [SAScalar X R] [SAScalar Y R]

variable (X) in
def mapLinear {d e} (f : d ⟶ e) : X.obj d →ₗ[R] X.obj e where
  __ := (X.map f).hom
  map_smul' := SAScalar.map_smul f


variable (X Y)

lemma mapLinear_id (d) : mapLinear R X (𝟙 d) = LinearMap.id :=
  LinearMap.ext (ConcreteCategory.congr_hom (X.map_id d))

lemma mapLinear_comp {c d e} (f : c ⟶ d) (g : d ⟶ e) :
    mapLinear R X (f ≫ g) = (mapLinear R X g).comp (mapLinear R X f) :=
  LinearMap.ext (ConcreteCategory.congr_hom (X.map_comp f g))

@[implicit_reducible]
def outer : Bi AddCommGrpCat where
  obj d := AddCommGrpCat.of (X.obj d.1 ⊗[R] Y.obj d.2)
  map f := AddCommGrpCat.ofHom
    (TensorProduct.map (mapLinear R X f.1) (mapLinear R Y f.2)).toAddMonoidHom
  map_id _ := by
    rw [prod_id_fst, prod_id_snd, mapLinear_id, mapLinear_id, TensorProduct.map_id]; rfl
  map_comp _ _ := by
    rw [prod_comp_fst, prod_comp_snd, mapLinear_comp, mapLinear_comp, TensorProduct.map_comp]
    rfl


namespace outer

variable {X Y} {α β α' β' : SimplexCategoryᵒᵖ}

def elementary : X.obj α →+ Y.obj β →+ (outer R X Y).obj (α, β) :=
  biAdd (fun x y => x ⊗ₜ[R] y) (fun _ _ _ => TensorProduct.add_tmul ..)
    (fun _ _ _ => TensorProduct.tmul_add ..)

lemma elementary_smul (r : R) (x : X.obj α) (y : Y.obj β) :
    elementary R (r • x) y = elementary R x (r • y) :=
  TensorProduct.smul_tmul ..

lemma map_elementary (f : (α, β) ⟶ (α', β')) (x : X.obj α) (y : Y.obj β) :
    (outer R X Y).map f (elementary R x y) = elementary R (X.map f.1 x) (Y.map f.2 y) :=
  TensorProduct.map_tmul (mapLinear R X f.1) (mapLinear R Y f.2) ..

lemma pull_elementary {a' b' : ℕ} (f : ⦋a'⦌ ⟶ ⦋a⦌) (g : ⦋b'⦌ ⟶ ⦋b⦌)
    (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    (outer R X Y).pull f g (elementary R x y) = elementary R (X.map f.op x) (Y.map g.op y) :=
  map_elementary R (Prod.mkHom f.op g.op) x y


lemma hb_elementary (x : X _⦋a+1⦌) (y : Y _⦋b⦌) :
    (outer R X Y).hb (elementary R x y) = elementary R (boundary X x) y := by
  simp [Bi.hb_apply, Semi.alt, pull_elementary, boundary_apply, SimplicialObject.δ]

lemma vb_elementary (x : X _⦋a⦌) (y : Y _⦋b+1⦌) :
    (outer R X Y).vb (elementary R x y) = elementary R x (boundary Y y) := by
  simp [Bi.vb_apply, Semi.alt, pull_elementary, boundary_apply, SimplicialObject.δ]

variable {R} in
@[elab_as_elim] lemma induction {P : (outer R X Y).obj (α, β) → Prop}
    (z : (outer R X Y).obj (α, β))
    (_zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (elementary : ∀ x y, P (elementary R x y)) : P z :=
  TensorProduct.inductionOn z elementary add

variable {A : Type*} [AddCommGroup A]

def descend (f : X.obj α →+ Y.obj β →+ A)
    (h : ∀ (r : R) x y, f (r • x) y = f x (r • y)) :
    (outer R X Y).obj (α, β) →+ A :=
  TensorProduct.liftAddHom f h

lemma descend_elementary (f : X.obj α →+ Y.obj β →+ A) (h)
    (x : X.obj α) (y : Y.obj β) :
    descend R f h (elementary R x y) = f x y :=
  TensorProduct.liftAddHom_tmul f h x y


variable (X Y)

irreducible_def part (e : i+j=k) :
    (simpCx X).E i →+ (simpCx Y).E j →+ (outer R X Y).total.E k :=
  placeDesc X fun {_} _ =>
    (placeDesc Y fun {_} _ =>
      ((elementary R).compr₂ ((outer R X Y).cell (by omega))).flip).flip

lemma part_place (e : i+j=k) (hi : -(a:ℤ)=i) (hj : -(b:ℤ)=j)
    (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    part R X Y e (place X hi x) (place Y hj y) =
      (outer R X Y).cell (by omega) (elementary R x y) := by
  rw [part_def, placeDesc_place, AddMonoidHom.flip_apply, placeDesc_place]
  rfl

def pair : Pairing (simpCx X) (simpCx Y) (outer R X Y).total where
  f := part R X Y
  leibniz e di dj dk x y := by
    cases x using place_cases
    · simp
    cases y using place_cases
    · simp
    rename_i a hi x b hj y
    rw [part_place]
    cases a <;> cases b
    · exact ((outer R X Y).total_isLE _ (by omega)).allEq ..
    · rw [Bi.d_cell_left, vb_elementary, d_place_zero, d_place, part_place]
      simp [← hi]
    · rw [Bi.d_cell_right, hb_elementary, d_place_zero, d_place, part_place]
      simp
    · rw [Bi.d_cell, hb_elementary, vb_elementary, d_place, d_place, part_place, part_place]
      simp only [← hi, sign_neg]


lemma pair_place (e : i+j=k) (hi : -(a:ℤ)=i) (hj : -(b:ℤ)=j)
    (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    (pair R X Y).f e (place X hi x) (place Y hj y) =
      (outer R X Y).cell (by omega) (elementary R x y) :=
  part_place ..

lemma balanced : (pair R X Y).Balanced R := by
  intro i j k e r x y
  cases x using place_cases
  · simp
  cases y using place_cases
  · simp
  rw [← place_smul, ← place_smul, pair_place, pair_place, elementary_smul]

/-- Tensor of complexes to total complex of outer product. -/
def toTotal : (simpCx X).tensor R (simpCx Y) ⟶ₖ (outer R X Y).total :=
  (pair R X Y).lift (balanced R X Y)

lemma toTotal_place (e : i+j=k) (hi : -(a:ℤ)=i) (hj : -(b:ℤ)=j)
    (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    (toTotal R X Y).f k (tensor.mk R e (place X hi x) (place Y hj y)) =
      (outer R X Y).cell (by omega) (elementary R x y) := by
  rw [toTotal, Pairing.lift_mk, pair_place]

irreducible_def back (k : ℤ) :
    (outer R X Y).total.E k →+ ((simpCx X).tensor R (simpCx Y)).E k :=
  (outer R X Y).lift fun {_ _} _ =>
    descend R
      (biAdd (fun x y => tensor.mk R (by omega) (place X rfl x) (place Y rfl y))
        (by simp) (by simp))
      (by simp [place_smul])


lemma back_cell (e : -((a+b:ℕ):ℤ)=k) (x : X _⦋a⦌) (y : Y _⦋b⦌) :
    back R X Y k ((outer R X Y).cell e (elementary R x y)) =
      tensor.mk R (by omega) (place X rfl x) (place Y rfl y) := by
  rw [back_def, Bi.lift_cell, descend_elementary]
  rfl

lemma bijective (k : ℤ) : Bijective ((toTotal R X Y).f k) := by
  refine bijective_iff_has_inverse.mpr ⟨back R X Y k, ?_, ?_⟩
  · intro z
    induction z using tensor.induction with
    | zero => simp
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | mk i j e x y =>
      cases x using place_cases
      · simp
      cases y using place_cases
      · simp
      subst i; subst j
      rw [toTotal_place, back_cell]
  · intro z
    induction z using Bi.cell_induction with
    | zero => simp
    | add _ _ h h' => rw [map_add, map_add, h, h']
    | cell e z =>
      induction z using induction with
      | _zero => simp
      | add _ _ h h' => rw [map_add, map_add, map_add, h, h']
      | elementary => rw [back_cell, toTotal_place]

lemma qiso : (toTotal R X Y).Qiso :=
  Hom.qiso_of_bijective _ (bijective R X Y)

def spair : SPair X Y (outer R X Y).diag where
  app := elementary R
  natural f _ _ := map_elementary R (Prod.mkHom f f) ..

instance : SAScalar (outer R X Y).diag R where
  module d := inferInstanceAs (Module R (X.obj d ⊗[R] Y.obj d))
  map_smul f := (TensorProduct.map (mapLinear R X f) (mapLinear R Y f)).map_smul

lemma ez_pair :
    (pair R X Y).post (outer R X Y).ez = (spair R X Y).pair := by
  ext i j k e x y
  cases x using place_cases
  · simp
  cases y using place_cases
  · simp
  rw [Pairing.post_f_apply, pair_place, Bi.ez_cell _ _ rfl,
    SPair.pair_place _ _ _ _ rfl, Bi.dplace]
  congr 1
  simp only [SPair.shuffle_apply, Bi.shuffle_apply, pull_elementary]
  rfl

end outer


variable {X Y} [SAScalar Z R]

namespace SPair
variable {p : SPair X Y Z}

structure Bilinear (p : SPair X Y Z) : Prop where
  left : ∀ d (r : R) (x : X.obj d) y, p.app (r • x) y = r • p.app x y
  right : ∀ d (r : R) (x : X.obj d) y, p.app x (r • y) = r • p.app x y

variable {R}

namespace Bilinear
variable (h : Bilinear R p)

lemma pair (h : Bilinear R p) : p.pair.Bilinear R :=
  ⟨p.pair_left R h.left, p.pair_right R h.right⟩

def component (d) : X.obj d ⊗[R] Y.obj d →+ Z.obj d :=
  TensorProduct.liftAddHom p.app fun _ _ _ => by rw [h.left, h.right]

@[simp] lemma component_tmul {d} (x : X.obj d) (y : Y.obj d) :
    h.component d (x ⊗ₜ[R] y) = p.app x y :=
  TensorProduct.liftAddHom_tmul ..

lemma component_smul {d} (r : R) (z : X.obj d ⊗[R] Y.obj d) :
    h.component d (r • z) = r • h.component d z := by
  induction z with
  | add _ _ h h' => simp [smul_add, h, h']
  | tmul => rw [TensorProduct.smul_tmul', component_tmul, component_tmul, h.left]

def lift : SAHom (outer R X Y).diag Z where
  app d := h.component d
  natural {d _} f x := by
    change X.obj d ⊗[R] Y.obj d at x
    change h.component _ (TensorProduct.map (mapLinear R X f) (mapLinear R Y f) x) =
      Z.map f (h.component _ x)
    induction x with
    | add _ _ h h' => simp [h, h']
    | tmul => simp [natural, mapLinear]


lemma lift_spair {d} (x : X.obj d) (y : Y.obj d) :
    h.lift.app d ((outer.spair R X Y).app x y) = p.app x y :=
  h.component_tmul x y

lemma lift_pair :
    (outer.spair R X Y).pair.post h.lift.chain = p.pair := by
  ext i j k e x y
  cases x using place_cases
  · simp
  cases y using place_cases
  · simp
  rw [Pairing.post_f_apply, pair_place _ _ _ _ rfl, pair_place _ _ _ _ rfl, SAHom.chain_place]
  simp only [shuffle_apply, map_sh, lift_spair]

lemma factorization :
    p.pair.lift h.pair.balanced =
      h.lift.chain.comp ((outer R X Y).ez.comp (outer.toTotal R X Y)) := by
  apply tensor.hom_ext
  intro i j k e x y
  rw [Pairing.lift_mk, ← h.lift_pair, ← outer.ez_pair]
  simp [outer.toTotal]

lemma qiso_iff : (p.pair.lift h.pair.balanced).Qiso ↔ h.lift.chain.Qiso := by
  rw [h.factorization]
  have q := (outer R X Y).ez_qiso.comp (outer.qiso R X Y)
  exact ⟨q.cancel_right, fun h => h.comp q⟩


end Bilinear

variable (R) in
structure IsTensor (p : SPair X Y Z) : Prop extends Bilinear R p where
  bijective : ∀ d, Bijective (toBilinear.component d)

theorem IsTensor.qiso (hp : IsTensor R p) :
    (p.pair.lift hp.pair.balanced).Qiso :=
  hp.qiso_iff.mpr (hp.lift.qiso hp.bijective)

variable (R) in
lemma isTensor_iff (p : SPair X Y Z) :
    p.IsTensor R ↔ ∀ d, ∃ e : (X.obj d ⊗[R] Y.obj d) ≃ₗ[R] Z.obj d,
      ∀ x y, e (x ⊗ₜ[R] y) = p.app x y := by
  constructor
  · intro h d
    exact ⟨LinearEquiv.ofBijective
      { __ := h.component d, map_smul' := h.component_smul } (h.bijective d),
      h.component_tmul⟩
  · intro h
    choose e he using h
    have hb : p.Bilinear R :=
      ⟨fun _ _ _ _ => by rw [← he, ← he, ← map_smul, TensorProduct.smul_tmul'],
       fun _ _ _ _ => by rw [← he, ← he, ← map_smul, TensorProduct.tmul_smul]⟩
    refine ⟨hb, fun d => ?_⟩
    have : ⇑(hb.component d) = ⇑(e d) := funext fun x => by
      induction x <;> simp [*]
    rw [this]
    exact (e d).bijective

end SPair


lemma outer.isTensor : (outer.spair R X Y).IsTensor R :=
  (SPair.isTensor_iff ..).mpr (fun _ => ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩)

end

variable (K : Type*) [Field K]

variable {K} in
/-- Künneth formula over a field. -/
theorem SPair.IsTensor.kunneth [SAScalar X K] [SAScalar Y K] [SAScalar Z K]
    {p : SPair X Y Z} (hp : p.IsTensor K) : p.pair.Kunneth K :=
  (Pairing.kunneth_iff_qiso_lift hp.pair).mpr hp.qiso

/-! ## Simplicial sets -/

namespace Product

variable {U : SSet.{u}} {V : SSet.{v}} {W : SSet.{w}}

/-- Predicate on a product: it exhibits a product. -/
def Cartesian (p : Product U V W) : Prop :=
  ∀ d, Bijective (fun z : U.obj d × V.obj d => p.app z.1 z.2)

variable {p : Product U V W}
  {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [Module R A] [Module R B] [Module R C]


lemma Cartesian.isTensor (hp : p.Cartesian) (m : A →+ B →+ C)
    (e : A ⊗[R] B ≃ₗ[R] C) (he : ∀ x y, e (x ⊗ₜ[R] y) = m x y) :
    (p.lift m).IsTensor R := by
  rw [SPair.isTensor_iff]
  intro d
  let l : U.obj d × V.obj d ≃ W.obj d := Equiv.ofBijective _ (hp d)
  let E : (free A U).obj d ⊗[R] (free B V).obj d ≃ₗ[R] (free C W).obj d :=
    (finsuppTensorFinsupp R R A B (U.obj d) (V.obj d)).trans (Finsupp.lcongr l e)
  refine ⟨E, fun x y => ?_⟩
  induction x using free_induction with
  | zero => simp
  | add _ _ h h' => simp [TensorProduct.add_tmul, h, h']
  | atom x a =>
    induction y using free_induction with
    | zero => simp
    | add _ _ h h' => simp [TensorProduct.tmul_add, h, h']
    | atom y b =>
      rw [lift_atom]
      change (Finsupp.lcongr l e)
        (finsuppTensorFinsupp R R A B _ _ (Finsupp.single x a ⊗ₜ[R] Finsupp.single y b)) = _
      rw [finsuppTensorFinsupp_single, Finsupp.lcongr_single, he]
      rfl

lemma Cartesian.isTensor_mul (hp : p.Cartesian) :
    (p.lift (AddMonoidHom.mul : R →+ R →+ R)).IsTensor R :=
  hp.isTensor R _ (TensorProduct.lid R R) (fun _ _ => rfl)


lemma Cartesian.qiso (hp : p.Cartesian) :
    ((p.over R).lift (p.over_bilinear R).balanced).Qiso :=
  (hp.isTensor_mul R).qiso

lemma Cartesian.kunneth (hp : p.Cartesian) : (p.over K).Kunneth K :=
  (hp.isTensor_mul K).kunneth

end Product

variable (U V : SSet.{u})

lemma couple_cartesian : (couple U V).Cartesian := fun _ => bijective_id

lemma cross_bilinear : (cross R U V).Bilinear R :=
  (couple U V).over_bilinear R

theorem cross_qiso :
    ((cross R U V).lift (cross_bilinear R U V).balanced).Qiso :=
  (couple_cartesian U V).qiso R

theorem cross_kunneth : (cross K U V).Kunneth K :=
  (couple_cartesian U V).kunneth K

variable (C : Type*) [Category* C] (D : Type*) [Category* D]

lemma nerveProduct_cartesian : (nerveProduct (𝟭 (C × D))).Cartesian :=
  fun _ => bijective_iff_has_inverse.mpr
    ⟨fun z => (z ⋙ CategoryTheory.Prod.fst C D, z ⋙ CategoryTheory.Prod.snd C D), fun _ => rfl, fun _ => rfl⟩

theorem barCross_kunneth : (barCross C D).Kunneth ℚ :=
  (nerveProduct_cartesian C D).kunneth ℚ

end OAI.NumberTheory.Transcendence.SC
