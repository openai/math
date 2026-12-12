module

public import OAI.NumberTheory.Transcendence.Geo.Cx.KunnethExact
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex

/-!
# Tensor products of cochain complexes

For commutative-ring complexes, `X.tensor R Y` uses direct-sum
totalization (terms defeq `GrTensor`, or via `tensor.termEquiv`).
`tensor.mk R h x y` is the elementary tensor for h : i+j=k.
`induction z using tensor.induction` to reduce to these.
`tensor.pairing R X Y` is the tautological pairing,
representing bilinear pairings; `p.lift` lifts one.

`tensor.kunneth_field` is Künneth over fields, from a more general
flat case. We déviss via cycles as a subcomplex, reducing (thanks to
KunnethExact) to complexes with zero differential.
-/

@[expose] public section
noncomputable section

open Function
open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cx

variable {i i' j j' k k' : ℤ}

namespace GrTensor

variable (R : Type*) [CommRing R] {X Y : Cx} [X.Scalar R] [Y.Scalar R]

-- Make the differential opaque to protect defeq tests.
irreducible_def diff (t : k+1=k') :
    GrTensor R X.E Y.E k →ₗ[R] GrTensor R X.E Y.E k' :=
  left _ (fun {_ _} h => X.dLinear R h) t + right _ (fun {_ _} h => Y.dLinear R h) t

lemma diff_mk (t : k+1=k') (h : i+j=k) (hi : i+1=i') (hj : j+1=j')
    (x : X.E i) (y : Y.E j) :
    diff R t (mk R h x y) =
      mk R (by omega) (X.d hi x) y + sign i • mk R (by omega) x (Y.d hj y) := by
  rw [diff_def, LinearMap.add_apply, left_mk _ _ _ _ hi, right_mk _ _ _ _ hj]
  simp

lemma diff_diff {k'' : ℤ} (t : k+1=k') (u : k'+1=k'') (z : GrTensor R X.E Y.E k) :
    diff R u (diff R t z) = 0 := by
  induction z using induction_on with
  | zero => simp
  | add _ _ ha hb => simp [ha, hb]
  | mk =>
    simp [diff_mk _ _ _ rfl rfl, sign_add]

end GrTensor

/-- Tensor product using direct sums on diagonals. -/
@[implicit_reducible]
def tensor (R : Type*) [CommRing R] (X Y : Cx) [X.Scalar R] [Y.Scalar R] : Cx where
  E k := .of (Π₀ i, X.E i ⊗[R] Y.E (k-i))
  d t := (GrTensor.diff (X := X) (Y := Y) R t).toAddMonoidHom
  d_d := GrTensor.diff_diff (X := X) (Y := Y) R

namespace tensor

variable (R : Type*) [CommRing R] (X Y : Cx) [X.Scalar R] [Y.Scalar R]

instance scalar : (X.tensor R Y).Scalar R where
  inst k := (inferInstance : Module R (Π₀ i, X.E i ⊗[R] Y.E (k-i)))
  d_smul := fun h => (GrTensor.diff (X := X) (Y := Y) R h).map_smul

section
attribute [local instance] scalarInt
end

/-- Identification with the graded tensor. The types are defeq;
we still recommend using this equivalence rather than relying on
defeq. (The terms of the complex use DFinsupp rather than DirectSum,
for instance compatibility at lower transparency.) -/
def termEquiv (k : ℤ) :
    (X.tensor R Y).E k ≃ₗ[R] GrTensor R X.E Y.E k :=
  LinearEquiv.refl R _

variable {X Y}

lemma termEquiv_d (t : k+1=k') (z : (X.tensor R Y).E k) :
    termEquiv R X Y k' ((X.tensor R Y).d t z) =
      GrTensor.diff R t (termEquiv R X Y k z) := rfl

/-- Elementary tensor. -/
def mk (h : i+j=k) :
    X.E i →ₗ[R] Y.E j →ₗ[R] (X.tensor R Y).E k :=
  (GrTensor.mk R h).compr₂ (termEquiv R X Y k).symm.toLinearMap

@[simp] lemma termEquiv_symm_mk (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (termEquiv R X Y k).symm (GrTensor.mk R h x y) = mk R h x y := rfl

@[simp] lemma termEquiv_mk (h : i+j=k) (x : X.E i) (y : Y.E j) :
    termEquiv R X Y k (mk R h x y) = GrTensor.mk R h x y := by
  rw [← termEquiv_symm_mk, LinearEquiv.apply_symm_apply]

lemma d_mk (t : k+1=k') (h : i+j=k) (hi : i+1=i') (hj : j+1=j')
    (x : X.E i) (y : Y.E j) :
    (X.tensor R Y).d t (mk R h x y) =
      mk R (by omega) (X.d hi x) y + sign i • mk R (by omega) x (Y.d hj y) := by
  apply (termEquiv R X Y k').injective
  simp [termEquiv_d, GrTensor.diff_mk _ _ _ hi hj]

@[simp] lemma reindex_mk (g : k=k') (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (X.tensor R Y).reindex g (mk R h x y) = mk R (h.trans g) x y := by subst k'; rfl

@[simp] lemma mk_reindex_left (g : i=i') (h : i'+j=k) (x : X.E i) (y : Y.E j) :
    mk R h (X.reindex g x) y = mk R (by omega) x y := by subst i'; rfl

@[simp] lemma mk_reindex_right (g : j=j') (h : i+j'=k) (x : X.E i) (y : Y.E j) :
    mk R h x (Y.reindex g y) = mk R (by omega) x y := by subst j'; rfl

variable (X Y) in
/-- Tautological pairing. -/
def pairing : Pairing X Y (X.tensor R Y) where
  f h := biAdd (fun x y => mk R h x y) (by simp) (by simp)
  leibniz h hi hj hk x y := d_mk R hk h hi hj x y

@[simp] lemma pairing_f_apply (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (pairing R X Y).f h x y = mk R h x y := rfl

@[simp] lemma cycle_mk (h : i+j=k) {x : X.E i} {y : Y.E j} (hx : X.Cycle x) (hy : Y.Cycle y) :
    (X.tensor R Y).Cycle (mk R h x y) :=
  (pairing R X Y).cycle h hx hy

variable {R}

@[simp] lemma bilinear_pairing : (pairing R X Y).Bilinear R := by
  constructor <;> intro i j k h r x y <;> simp

@[elab_as_elim] lemma induction {motive : (X.tensor R Y).E k → Prop}
    (z : (X.tensor R Y).E k) (zero : motive 0)
    (mk : ∀ i j (h : i+j=k) (x : X.E i) (y : Y.E j), motive (mk R h x y))
    (add : ∀ a b, motive a → motive b → motive (a + b)) :
    motive z := by
  obtain ⟨z,rfl⟩ := (termEquiv R X Y k).symm.surjective z
  induction z using GrTensor.induction_on with
  | zero => simpa
  | mk => rw [termEquiv_symm_mk]; apply mk
  | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb

lemma hom_ext {Z : Cx} {f g : X.tensor R Y ⟶ₖ Z}
    (h : ∀ i j k (e : i+j=k) (x : X.E i) (y : Y.E j),
      f.f k (mk R e x y) = g.f k (mk R e x y)) : f = g := by
  ext k z
  induction z using induction <;> simp_all

section
variable {M : Type*} [AddCommGroup M]

variable (R) in
irreducible_def liftAdd
    (f : ∀ {i j : ℤ}, i+j=k → X.E i →+ Y.E j →+ M)
    (hf : ∀ {i j : ℤ} (h : i+j=k) (r : R) x y, f h (r • x) y = f h x (r • y)) :
    (X.tensor R Y).E k →+ M :=
  (GrTensor.liftAdd R f hf).comp (termEquiv R X Y k).toLinearMap.toAddMonoidHom

@[simp] lemma liftAdd_mk
    (f : ∀ {i j : ℤ}, i+j=k → X.E i →+ Y.E j →+ M)
    (hf) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    liftAdd R f hf (mk R h x y) = f h x y := by
  simp [liftAdd_def]

variable [Module R M]

irreducible_def liftLinear (f : ∀ {i j : ℤ}, i+j=k → X.E i →ₗ[R] Y.E j →ₗ[R] M) :
    (X.tensor R Y).E k →ₗ[R] M :=
  GrTensor.lift f ∘ₗ (termEquiv R X Y k).toLinearMap

@[simp] lemma liftLinear_mk (f : ∀ {i j : ℤ}, i+j=k → X.E i →ₗ[R] Y.E j →ₗ[R] M)
    (h : i+j=k) (x : X.E i) (y : Y.E j) :
    liftLinear f (mk R h x y) = f h x y := by
  simp [liftLinear_def]

end

end tensor

variable {R S : Type*} [CommRing R] [CommRing S] {X Y Z X' Y' : Cx}

/-! ## Universal property -/

namespace Pairing

def Balanced (p : Pairing X Y Z) (R : Type*) [CommRing R] [X.Scalar R] [Y.Scalar R] : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (r : R) (x : X.E i) (y : Y.E j),
    p.f h (r • x) y = p.f h x (r • y)

variable [X.Scalar R] [Y.Scalar R] {p : Pairing X Y Z}

lemma Bilinear.balanced [Z.Scalar R] (hp : p.Bilinear R) : p.Balanced R := by
  intro i j k h r x y
  rw [hp.left, hp.right]

lemma Balanced.post {Z' : Cx} (hp : p.Balanced R) (c : Z ⟶ₖ Z') : (p.post c).Balanced R := by
  intro i j k h r x y
  simp [hp h]

lemma Balanced.pre [X'.Scalar S] [Y'.Scalar S] {a : X' ⟶ₖ X} {b : Y' ⟶ₖ Y}
    (hp : p.Balanced R)
    {σ : S →+* R} (ha : a.Semilinear σ) (hb : b.Semilinear σ) :
    (p.pre a b).Balanced S := by
  intro i j k h r x y
  rw [pre_f_apply, pre_f_apply, ha, hb, hp]

/-- Lift a balanced pairing (e.g., use `hp.balanced` if bilinear). -/
def lift (p : Pairing X Y Z) (hp : p.Balanced R) :
    X.tensor R Y ⟶ₖ Z where
  f _ := tensor.liftAdd R p.f (fun h => hp h)
  comm t z := by
    induction z using tensor.induction with
    | zero => simp
    | add _ _ ha hb => simp [ha,hb]
    | mk _ _ h =>
      rw [tensor.d_mk R t h rfl rfl, tensor.liftAdd_mk, leibniz p h rfl rfl t]
      simp

@[simp] lemma lift_mk (hp : p.Balanced R) (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (p.lift hp).f k (tensor.mk R h x y) = p.f h x y :=
  tensor.liftAdd_mk ..

@[simp] lemma pairing_post_lift (hp : p.Balanced R) :
    (tensor.pairing R X Y).post (p.lift hp) = p := by ext; simp

lemma semilinear_lift [Z.Scalar S] (hp : p.Balanced R) {σ : R →+* S}
    (hs : ∀ ⦃i j k⦄ (h : i+j=k) (r : R) x y, p.f h (r • x) y = σ r • p.f h x y) :
    (p.lift hp).Semilinear σ := by
  intro k r z
  induction z using tensor.induction with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb, smul_add]
  | mk =>
    rw [← LinearMap.smul_apply, ← map_smul, lift_mk, lift_mk, hs]

lemma Bilinear.linear_lift [Z.Scalar R] (hp : p.Bilinear R) :
    (p.lift hp.balanced).Linear R :=
  p.semilinear_lift hp.balanced (σ := RingHom.id R) hp.left

end Pairing

namespace tensor

variable [X.Scalar R] [Y.Scalar R]

lemma balanced_post (f : X.tensor R Y ⟶ₖ Z) : ((pairing R X Y).post f).Balanced R :=
  bilinear_pairing.balanced.post f

@[simp] lemma lift_post (f : X.tensor R Y ⟶ₖ Z) :
    ((pairing R X Y).post f).lift (balanced_post f) = f :=
  hom_ext (by intros; simp)

@[simp] lemma lift_pairing :
    (pairing R X Y).lift bilinear_pairing.balanced = Hom.id _ :=
  hom_ext (by intros; simp)

lemma bilinear_post_iff [Z.Scalar R] (f : X.tensor R Y ⟶ₖ Z) :
    ((pairing R X Y).post f).Bilinear R ↔ f.Linear R := by
  refine ⟨fun h => ?_, fun h => bilinear_pairing.post h⟩
  simpa using h.linear_lift

/-! ## Tensoring maps -/

section

variable [X'.Scalar S] [Y'.Scalar S] {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'} {σ : R →+* S}

def semimap (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    X.tensor R Y ⟶ₖ X'.tensor S Y' :=
  ((pairing S X' Y').pre f g).lift (bilinear_pairing.balanced.pre hf hg)

variable (hf : f.Semilinear σ) (hg : g.Semilinear σ)

@[simp] lemma semimap_mk (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (semimap hf hg).f k (mk R h x y) = mk S h (f.f i x) (g.f j y) := by simp [semimap]

lemma maps_semimap :
    (pairing R X Y).Maps (pairing S X' Y') f g (semimap hf hg) := by
  intro i j k h x y; simp

lemma semilinear_semimap : (semimap hf hg).Semilinear σ := by
  apply Pairing.semilinear_lift
  intro i j k h r x y
  simp [hf.map_smul]

lemma comp_semimap {T : Type*} [CommRing T] {τ : S →+* T} {ρ : R →+* T}
    [RingHomCompTriple σ τ ρ]
    {U V : Cx} [U.Scalar T] [V.Scalar T]
    {a : X' ⟶ₖ U} {b : Y' ⟶ₖ V} (ha : a.Semilinear τ) (hb : b.Semilinear τ) :
    (semimap ha hb).comp (semimap hf hg) =
      semimap (σ := ρ) (ha.comp hf) (hb.comp hg) :=
  hom_ext (by intros; simp)

end

section
variable [X'.Scalar R] [Y'.Scalar R] {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'}

/-- Tensoring linear maps. -/
def map (hf : f.Linear R) (hg : g.Linear R) : X.tensor R Y ⟶ₖ X'.tensor R Y' :=
  semimap hf.semi hg.semi

@[simp] lemma map_id :
    map (f := Hom.id X) (g := Hom.id Y) (R := R) Hom.linear_id Hom.linear_id =
      Hom.id _ :=
  hom_ext (by intros; simp [map])

variable (hf : f.Linear R) (hg : g.Linear R)

@[simp] lemma map_mk (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (map hf hg).f k (mk R h x y) = mk R h (f.f i x) (g.f j y) :=
  semimap_mk ..

lemma maps_map :
    (pairing R X Y).Maps (pairing R X' Y') f g (map hf hg) :=
  maps_semimap ..

@[simp] lemma linear_map : (map hf hg).Linear R :=
  semilinear_semimap hf.semi hg.semi

lemma termEquiv_map (z : (X.tensor R Y).E k) :
    termEquiv R X' Y' k ((map hf hg).f k z) =
      GrTensor.map (f.fLinear hf) (g.fLinear hg) k (termEquiv R X Y k z) := by
  induction z using induction <;> simp_all

lemma comp_map {U V : Cx} [U.Scalar R] [V.Scalar R]
    {a : X' ⟶ₖ U} {b : Y' ⟶ₖ V} (ha : a.Linear R) (hb : b.Linear R) :
    (map ha hb).comp (map hf hg) = map (ha.comp hf) (hb.comp hg) :=
  hom_ext (by intros; simp)

end

/-! ## Symmetry -/

variable (R X Y) in
def braid : X.tensor R Y ⟶ₖ Y.tensor R X :=
  (pairing R Y X).flip.lift bilinear_pairing.flip.balanced

@[simp] lemma braid_mk (h : i+j=k) (x : X.E i) (y : Y.E j) :
    (braid R X Y).f k (mk R h x y) = sign (i*j) • mk R (by omega) y x := by simp [braid]

@[simp] lemma linear_braid : (braid R X Y).Linear R :=
  bilinear_pairing.flip.linear_lift

@[simp] lemma braid_braid :
    (braid R Y X).comp (braid R X Y) = Hom.id _ :=
  hom_ext (by intro i j k h x y; simp [mul_comm i j])

@[simp] lemma post_braid : (pairing R X Y).post (braid R X Y) = (pairing R Y X).flip :=
  Pairing.pairing_post_lift ..

variable (R X Y) in
def braidIso : X.tensor R Y ≅ Y.tensor R X where
  hom := braid R X Y
  inv := braid R Y X
  hom_inv_id := braid_braid
  inv_hom_id := braid_braid

@[simp] lemma qiso_braid : (braid R X Y).Qiso :=
  iso_qiso (braidIso ..)

lemma kunneth_iff : (pairing R X Y).Kunneth R ↔ (pairing R Y X).Kunneth R := by
  rw [← Pairing.post_kunneth_iff bilinear_pairing linear_braid qiso_braid,
    post_braid, Pairing.flip_kunneth_iff]


section
variable [X'.Scalar R] [Y'.Scalar R] {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'}
  (hf : f.Linear R) (hg : g.Linear R)

lemma map_injective
    (h : ∀ i, Injective (TensorProduct.map (f.fLinear hf i) (g.fLinear hg (k-i)))) :
    Injective ((map hf hg).f k) := by
  intro x y e
  apply (termEquiv R X Y k).injective
  have inj : Injective (GrTensor.map (f.fLinear hf) (g.fLinear hg) k) :=
    (DirectSum.lmap_injective _).mpr h
  exact inj (by rw [← termEquiv_map, ← termEquiv_map, e])

lemma map_surjective
    (h : ∀ i, Surjective (TensorProduct.map (f.fLinear hf i) (g.fLinear hg (k-i)))) :
    Surjective ((map hf hg).f k) := by
  have surj : Surjective (GrTensor.map (f.fLinear hf) (g.fLinear hg) k) :=
    (DirectSum.lmap_surjective _).mpr h
  intro y
  obtain ⟨x, hx⟩ := surj (termEquiv R X' Y' k y)
  obtain ⟨x, rfl⟩ := (termEquiv R X Y k).surjective x
  exact ⟨x, (termEquiv R X' Y' k).injective (by rw [termEquiv_map,hx])⟩

lemma map_exact {U V : Cx} [U.Scalar R] [V.Scalar R]
    {a : X' ⟶ₖ U} {b : Y' ⟶ₖ V} (ha : a.Linear R) (hb : b.Linear R)
    (h : ∀ i, Exact (TensorProduct.map (f.fLinear hf i) (g.fLinear hg (k-i)))
      (TensorProduct.map (a.fLinear ha i) (b.fLinear hb (k-i)))) :
    Exact ((map hf hg).f k) ((map ha hb).f k) := by
  have ex : Exact (GrTensor.map (f.fLinear hf) (g.fLinear hg) k)
      (GrTensor.map (a.fLinear ha) (b.fLinear hb) k) := exact_lmap h
  intro y
  rw [← (termEquiv R U V k).injective.eq_iff, map_zero, termEquiv_map, ex]
  constructor
  · rintro ⟨x, e⟩
    obtain ⟨x, rfl⟩ := (termEquiv R X Y k).surjective x
    exact ⟨x, (termEquiv R X' Y' k).injective (by rw [termEquiv_map,e])⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_, (termEquiv_map hf hg x).symm⟩

end
end tensor

namespace ShortExact

variable [X.Scalar R] [Y.Scalar R] [Z.Scalar R] {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}
  (s : ShortExact f g) (hf : f.Linear R) (hg : g.Linear R)
  (W : Cx) [W.Scalar R] (flat : ∀ i, Module.Flat R (W.E i))

include s flat

lemma tensorRight :
    ShortExact (tensor.map hf (Hom.linear_id (X := W))) (tensor.map hg Hom.linear_id) where
  inj _ := tensor.map_injective _ _ (fun i =>
    Module.Flat.rTensor_preserves_injective_linearMap (f.fLinear hf i) (s.inj i))
  exact _ := tensor.map_exact _ _ _ _ (fun i =>
    Module.Flat.rTensor_exact _ (show Exact (f.fLinear hf i) (g.fLinear hg i) from s.exact i))
  surj _ := tensor.map_surjective _ _ (fun i =>
    LinearMap.rTensor_surjective _ (g := g.fLinear hg i) (s.surj i))

lemma tensorLeft :
    ShortExact (tensor.map (Hom.linear_id (X := W)) hf) (tensor.map Hom.linear_id hg) where
  inj _ := tensor.map_injective _ _ (fun _ =>
    Module.Flat.lTensor_preserves_injective_linearMap (f.fLinear hf _) (s.inj _))
  exact k := tensor.map_exact _ _ _ _ (fun i =>
    Module.Flat.lTensor_exact _ (show Exact (f.fLinear hf (k-i)) (g.fLinear hg (k-i))
      from s.exact _))
  surj _ := tensor.map_surjective _ _ (fun _ =>
    LinearMap.lTensor_surjective _ (g := g.fLinear hg _) (s.surj _))

end ShortExact

/-! ## Künneth for tensors -/

/-- All differentials zero. -/
def ZeroDiff (X : Cx) : Prop := ∀ i (x : X.E i), X.Cycle x

namespace ZeroDiff

lemma d (h : X.ZeroDiff) (e : i+1=j) (x : X.E i) : X.d e x = 0 :=
  (h i x).d_zero e

lemma cl_bijective (h : X.ZeroDiff) (i : ℤ) : Bijective (X.cl (i := i)) := by
  constructor
  · intro x y e
    rw [cl_eq_cl (h i x) (h i y)] at e
    obtain ⟨t, ht⟩ := e
    rw [h.d] at ht
    exact sub_eq_zero.mp ht.symm
  · intro z
    obtain ⟨x, _, rfl⟩ := cl_surj z
    exact ⟨x,rfl⟩

section

variable (R : Type*) [Ring R] [X.Scalar R]

def clEquiv (h : X.ZeroDiff) (i : ℤ) : X.E i ≃ₗ[R] X.H i :=
  LinearEquiv.ofBijective
    { toFun := X.cl
      map_add' := fun _ _ => cl_add (h i _) (h i _)
      map_smul' := fun _ _ => cl_smul _ (h i _) }
    (h.cl_bijective i)

@[simp] lemma clEquiv_apply (h : X.ZeroDiff) (x : X.E i) :
    h.clEquiv R i x = X.cl x := rfl

end

variable (R) in
lemma tensor [X.Scalar R] [Y.Scalar R] (hx : X.ZeroDiff) (hy : Y.ZeroDiff) :
    (X.tensor R Y).ZeroDiff := by
  intro k z
  induction z using Cx.tensor.induction with
  | zero => exact cycle_zero
  | add _ _ ha hb => exact ha.add hb
  | mk => exact Cx.tensor.cycle_mk R _ (hx ..) (hy ..)

end ZeroDiff

/-- Subcomplex of cycles. -/
def cyclesSubcomplex (X : Cx) : X.Subcomplex where
  obj := X.cycles
  d_mem _ _ _ := cycle_d ..

@[simp] lemma mem_cyclesSubcomplex (x : X.E i) :
    x ∈ X.cyclesSubcomplex i ↔ X.Cycle x := Iff.rfl

instance (T : Type*) [Ring T] [X.Scalar T] : X.cyclesSubcomplex.Stable T where
  smul_mem r _ hx := Cycle.smul r hx

lemma zeroDiff_cyclesSubcomplex (X : Cx) : X.cyclesSubcomplex.cx.ZeroDiff :=
  fun _ x => (X.cyclesSubcomplex.cycle_iff x).mpr (X.cyclesSubcomplex.val_mem x)

lemma zeroDiff_quot_cyclesSubcomplex (X : Cx) : X.cyclesSubcomplex.quot.ZeroDiff := by
  intro i x
  obtain ⟨x,rfl⟩ := X.cyclesSubcomplex.π_surjective x
  simp [Cycle]

namespace tensor
variable [X.Scalar R] [Y.Scalar R]

lemma kunneth_zeroDiff (hx : X.ZeroDiff) (hy : Y.ZeroDiff) :
    (pairing R X Y).Kunneth R := by
  refine ⟨bilinear_pairing, fun k => ?_⟩
  let E := GrTensor.congr (hx.clEquiv R) (hy.clEquiv R) k
  let F := (termEquiv R X Y k).symm.trans ((hx.tensor R hy).clEquiv R k)
  rw [← Bijective.of_comp_iff _ E.bijective]
  have : (pairing R X Y).kunnethMap bilinear_pairing k ∘ E = F := by
    funext z
    simp only [comp_apply]
    induction z using GrTensor.induction_on with
    | zero => simp
    | add _ _ ha hb => simp [ha,hb]
    | mk i j => simp [E,F,hx i,hy j]
  rw [this]
  exact F.bijective

/-- With fixed right factor flat on terms and cohomology, reduce the left to
its cycles and quotient by them. -/
lemma kunneth_of_cycles (ft : ∀ i, Module.Flat R (Y.E i))
    (fh : ∀ i, Module.Flat R (Y.H i))
    (hc : (pairing R X.cyclesSubcomplex.cx Y).Kunneth R)
    (hq : (pairing R X.cyclesSubcomplex.quot Y).Kunneth R) :
    (pairing R X Y).Kunneth R := by
  let c := X.cyclesSubcomplex
  have li : c.ι.Linear R := c.linear_ι
  have lp : c.π.Linear R := c.linear_π
  exact
    (c.shortExact.pairLeft (c.shortExact.tensorRight li lp Y ft)
      (maps_map li Hom.linear_id) (maps_map lp Hom.linear_id)).mid
      (c.shortExact.linear_les li lp) fh hc bilinear_pairing hq

lemma kunneth_zeroDiff_right (hy : Y.ZeroDiff) (ft : ∀ i, Module.Flat R (Y.E i)) :
    (pairing R X Y).Kunneth R :=
  kunneth_of_cycles ft (fun i => Module.Flat.of_linearEquiv (hy.clEquiv R i).symm)
    (kunneth_zeroDiff (zeroDiff_cyclesSubcomplex X) hy)
    (kunneth_zeroDiff (zeroDiff_quot_cyclesSubcomplex X) hy)

lemma kunneth_zeroDiff_left (hx : X.ZeroDiff) (ft : ∀ i, Module.Flat R (X.E i)) :
    (pairing R X Y).Kunneth R :=
  kunneth_iff.mpr (kunneth_zeroDiff_right hx ft)

/-- Künneth for a tensor product when, say, X has flat cycles and boundaries
(i.e. terms of the cycles and quotient complexes), Y is flat with flat H. -/
lemma kunneth_flat
    (fc : ∀ i, Module.Flat R (X.cyclesSubcomplex.cx.E i))
    (fq : ∀ i, Module.Flat R (X.cyclesSubcomplex.quot.E i))
    (ft : ∀ i, Module.Flat R (Y.E i)) (fh : ∀ i, Module.Flat R (Y.H i)) :
    (pairing R X Y).Kunneth R :=
  kunneth_of_cycles ft fh
    (kunneth_zeroDiff_left (zeroDiff_cyclesSubcomplex X) fc)
    (kunneth_zeroDiff_left (zeroDiff_quot_cyclesSubcomplex X) fq)

end tensor

section Field
variable {K : Type*} [Field K]

theorem tensor.kunneth_field (K : Type*) [Field K] (X Y : Cx) [X.Scalar K] [Y.Scalar K] :
    (pairing K X Y).Kunneth K := by
  apply kunneth_flat <;> intro <;> infer_instance

theorem Pairing.kunneth_iff_qiso_lift [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    {p : Pairing X Y Z} (hp : p.Bilinear K) :
    p.Kunneth K ↔ (p.lift hp.balanced).Qiso := by
  simpa only [pairing_post_lift] using
    (tensor.kunneth_field K X Y).post_iff_qiso hp.linear_lift

lemma tensor.qiso_map_field [X.Scalar K] [Y.Scalar K] [X'.Scalar K] [Y'.Scalar K]
    {f : X ⟶ₖ X'} {g : Y ⟶ₖ Y'} (lf : f.Linear K) (lg : g.Linear K)
    (hf : f.Qiso) (hg : g.Qiso) : (map lf lg).Qiso :=
  ((maps_map lf lg).kunneth_iff_qiso
    (kunneth_field ..) bilinear_pairing lf lg hf hg).mp (kunneth_field ..)

end Field

end OAI.NumberTheory.Transcendence.Cx
