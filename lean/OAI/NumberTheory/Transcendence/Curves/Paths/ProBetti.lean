module

import Mathlib.Topology.Algebra.Group.Units
public import OAI.NumberTheory.Transcendence.Curves.Paths.Matrices
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsTopology
public import OAI.NumberTheory.Transcendence.Curves.Paths.ProPath
public import Mathlib.Topology.Instances.Matrix
import Mathlib.RingTheory.FiniteType

/-!
# Truncated Betti coordinates of profinite paths

For coefficients in **any profinite commutative ring**, the class
of an ordinary path extends to profinite paths, continuously.
Any continuous map of profinite path groupoids (continuity on homs)
therefore induces linear maps on the truncated Betti modules.
This is the linear algebra we need to use Galois actions on paths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Series Function Matrix

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {w x y z : X}
section
variable {R S α β γ : Type u} {n : ℕ}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CompactSpace R] [TotallyDisconnectedSpace R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [CompactSpace S] [TotallyDisconnectedSpace S]

namespace PathBasis

variable (b : PathBasis X α)

theorem extendable_betti : ProPath.Extendable (b.betti R n : πpath x y → _) := by
  refine ProPath.extendable_of_hom
    ((magnusPrincipal R (.fin n)).comp (b.loops x).toMonoidHom)
    (fun p g => b.betti R n p * g.val) (fun p => continuous_const.mul continuous_subtype_val)
    (fun l p => (b.betti_trans l p).symm)

/-- Betti path classes with profinite coefficients. -/
def proBetti (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ) : ProPath x y → TWords R α n :=
  b.extendable_betti.extension

@[simp] theorem proBetti_of (p : πpath x y) :
    b.proBetti R n (.of p) = b.betti R n p := b.extendable_betti.extension_of _

@[fun_prop] theorem continuous_proBetti :
    Continuous (b.proBetti R n : ProPath x y → _) :=
  b.extendable_betti.continuous_extension

@[simp] theorem proBetti_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    b.proBetti R n (p.cast h k) = b.proBetti R n p := by subst_vars; rfl

@[simp] theorem aug_proBetti (p : ProPath x y) : aug (b.proBetti R n p) = 1 := by
  induction p using ProPath.induction
  · exact isClosed_eq (by fun_prop) continuous_const
  · simp

theorem isUnit_proBetti (p : ProPath x y) : IsUnit (b.proBetti R n p) :=
  isUnit_of_aug_one (b.aug_proBetti p)

@[simp] theorem proBetti_refl (x : X) : b.proBetti R n (.refl x) = 1 := by
  rw [← ProPath.of_refl, proBetti_of, betti_refl]

@[simp] theorem proBetti_trans (p : ProPath x y) (q : ProPath y z) :
    b.proBetti R n (p.trans q) = b.proBetti R n q * b.proBetti R n p := by
  induction p, q using ProPath.induction₂
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← ProPath.of_trans, proBetti_of, proBetti_of, proBetti_of, betti_trans]

@[simp] theorem proBetti_symm (p : ProPath x y) :
    b.proBetti R n p.symm = Ring.inverse (b.proBetti R n p) :=
  (b.isUnit_proBetti p).mul_left_cancel (by
    rw [← proBetti_trans, Ring.mul_inverse_cancel _ (b.isUnit_proBetti p)]; simp)

theorem map_proBetti {φ : R →+* S} (h : Continuous φ) (p : ProPath x y) :
    Series.map φ (b.proBetti R n p) = b.proBetti S n p := by
  induction p using ProPath.induction
  · exact isClosed_eq ((Series.continuous_map h).comp b.continuous_proBetti)
      b.continuous_proBetti
  · simp

@[simp] theorem trunc_proBetti {m : ℕ} (h : Bound.fin m ≤ .fin n) (p : ProPath x y) :
    trunc h (b.proBetti R n p) = b.proBetti R m p := by
  induction p using ProPath.induction
  · exact isClosed_eq (by fun_prop) b.continuous_proBetti
  · simp

theorem range_proBetti :
    Set.range (b.proBetti R n : ProPath x y → _) =
      closure (Set.range (b.betti R n : πpath x y → _)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    induction p using ProPath.induction
    · exact isClosed_closure.preimage b.continuous_proBetti
    · exact subset_closure ⟨_, (b.proBetti_of _).symm⟩
  · exact closure_minimal (by rintro _ ⟨p,rfl⟩; exact ⟨_, b.proBetti_of p⟩)
      (isCompact_range b.continuous_proBetti).isClosed

variable [Finite α]

theorem range_proBetti_of_finite [Finite R] :
    Set.range (b.proBetti R n : ProPath x y → _) =
      Set.range (b.betti R n : πpath x y → _) := by
  rw [range_proBetti, (Set.toFinite _).isClosed.closure_eq]

theorem exists_betti_eq [Finite R] (p : ProPath x y) :
    ∃ q : πpath x y, b.betti R n q = b.proBetti R n p :=
  show b.proBetti R n p ∈ Set.range (b.betti R n : πpath x y → _) from
    b.range_proBetti_of_finite.subset (Set.mem_range_self p)

@[simp] theorem push_proBetti (b' : PathBasis Y β) (f : C(X,Y)) (p : ProPath x y) :
    b.push R n b' f x y (b.proBetti R n p) =
      b'.proBetti R n (p.map f) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (by fun_prop)
  · simp

@[simp] theorem changeBasis_proBetti [Finite β] (b' : PathBasis X β) (p : ProPath x y) :
    b.changeBasis R n b' x y (b.proBetti R n p) =
      b'.proBetti R n p := by
  simpa [push_id_eq] using b.push_proBetti (R := R) (n := n) b' (.id X) p

@[simp] theorem transport_proBetti [Finite β] (b' : PathBasis X β)
    (p : πpath x y) (q : ProPath w x) :
    b.transport R n b' w p (b.proBetti R n q) =
      b'.proBetti R n (q.trans (.of p)) := by simp [transport_apply]

theorem proBetti_ext (x y : X) {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : TWords R α n →ₗ[R] M}
    (h : ∀ p : ProPath x y, f (b.proBetti R n p) = g (b.proBetti R n p)) : f = g :=
  b.betti_ext x y (fun p => by simpa using h (.of p))

theorem matrix_ext_pro (x y : X) {ι : Type*} {A B : Matrix ι (Word α n) R}
    (h : ∀ p : ProPath x y,
      A *ᵥ (b.proBetti R n p).coeff = B *ᵥ (b.proBetti R n p).coeff) : A = B :=
  b.matrix_ext x y (fun p => by simpa using h (.of p))

variable [DecidableEq α]

theorem transportGL_mulVec_proBetti (b' : PathBasis X α)
    (p : πpath x y) (q : ProPath w x) :
    (b.transportGL R n b' w p).val *ᵥ (b.proBetti R n q).coeff =
      (b'.proBetti R n (q.trans (.of p))).coeff := by
  rw [transportGL_val, toMatrix_mulVec, LinearEquiv.coe_coe, transport_proBetti]

theorem gl_ext_pro (x y : X) {A B : GL (Word α n) R}
    (h : ∀ p : ProPath x y,
      A.val *ᵥ (b.proBetti R n p).coeff = B.val *ᵥ (b.proBetti R n p).coeff) : A = B :=
  Units.ext (b.matrix_ext_pro x y h)

end PathBasis

/-! ## Maps between profinite path groupoids -/

/-- Map of profinite path groupoids, continuous on paths. -/
@[ext]
structure ProPathMap (f : X → Y) where
  map {x y : X} : ProPath x y → ProPath (f x) (f y)
  map_trans {x y z : X} (p : ProPath x y) (q : ProPath y z) :
    map (p.trans q) = (map p).trans (map q)
  continuous_map {x y : X} : Continuous (map (x := x) (y := y))

attribute [simp] ProPathMap.map_trans
attribute [fun_prop] ProPathMap.continuous_map

variable {f : X → Y} {g : Y → Z}

namespace ProPathMap
variable (F : ProPathMap f)

@[simp] theorem map_refl (x : X) : F.map (.refl x) = .refl (f x) := by
  apply (ProPath.trans_left_cancel_iff (F.map (.refl x)) ..).mp
  rw [← map_trans]
  simp

@[simp] theorem map_symm (p : ProPath x y) : F.map p.symm = (F.map p).symm := by
  apply (ProPath.trans_left_cancel_iff (F.map p) ..).mp
  rw [← map_trans]
  simp

@[simp] theorem map_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    F.map (p.cast h k) = (F.map p).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl

def comp (G : ProPathMap g) (F : ProPathMap f) : ProPathMap (g ∘ f) where
  map p := G.map (F.map p)
  map_trans := by simp
  continuous_map := G.continuous_map.comp F.continuous_map

@[simp] theorem comp_map (G : ProPathMap g) (p : ProPath x y) :
    (G.comp F).map p = G.map (F.map p) := rfl

def ofContinuousMap (f : C(X,Y)) : ProPathMap f where
  map := ProPath.map f
  map_trans := ProPath.map_trans f
  continuous_map := ProPath.continuous_map f

@[simp] theorem ofContinuousMap_map (f : C(X,Y)) (p : ProPath x y) :
    (ofContinuousMap f).map p = p.map f := rfl

end ProPathMap

namespace PathBasis

variable (b : PathBasis X α)

/-- Pull back profinite Betti classes to a multiplicative series. -/
def proPull (b' : PathBasis Y β) (R : Type u) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (F : ProPathMap f) : PathSeries X R β n where
  app p := b'.proBetti R n (F.map (.of p))
  aug_app := by simp
  app_trans := by simp

@[simp] theorem proPull_app (b' : PathBasis Y β) (F : ProPathMap f) (p : πpath x y) :
    (b'.proPull R n F).app p = b'.proBetti R n (F.map (.of p)) := rfl

variable [Finite α]

/-- Induced linear map in Betti coordinates. -/
def proPush (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y β) (F : ProPathMap f) (x y : X) :
    TWords R α n →ₗ[R] TWords R β n :=
  b.lift (b'.proPull R n F) x y

section
variable (b' : PathBasis Y β) (F : ProPathMap f)

@[simp] theorem proPush_proBetti (p : ProPath x y) :
    b.proPush R n b' F x y (b.proBetti R n p) =
      b'.proBetti R n (F.map p) := by
  induction p using ProPath.induction
  · exact isClosed_eq ((continuous_linear _).comp b.continuous_proBetti) (by fun_prop)
  · rw [proBetti_of, proPush, lift_betti, proPull_app]

@[simp] theorem proPush_betti (p : πpath x y) :
    b.proPush R n b' F x y (b.betti R n p) =
      b'.proBetti R n (F.map (.of p)) := by simp [proPush]

theorem proPush_comp [Finite β] (b'' : PathBasis Z γ) (G : ProPathMap g) (x y : X) :
    b.proPush R n b'' (G.comp F) x y =
      (b'.proPush R n b'' G (f x) (f y)).comp (b.proPush R n b' F x y) :=
  b.proBetti_ext x y (by simp)

@[simp] theorem proPush_ofContinuousMap (f : C(X,Y)) (x y : X) :
    b.proPush R n b' (.ofContinuousMap f) x y = b.push R n b' f x y :=
  b.proBetti_ext x y (by simp)

theorem proPush_mul (x y z : X) (u v : TWords R α n) :
    b.proPush R n b' F x z (u * v) =
      b.proPush R n b' F y z u * b.proPush R n b' F x y v :=
  b.lift_mul ..

@[simp] theorem proPush_one (x : X) : b.proPush R n b' F x x 1 = 1 := by
  simp [proPush]

@[simp] theorem aug_proPush (x y : X) (u : TWords R α n) :
    aug (b.proPush R n b' F x y u) = aug u :=
  b.aug_lift ..

theorem orderGE_proPush (x y : X) {u : TWords R α n} {m : ℕ} (h : u.OrderGE m) :
    (b.proPush R n b' F x y u).OrderGE m :=
  b.orderGE_lift _ _ _ h

theorem map_proPush {φ : R →+* S} (h : Continuous φ) (x y : X) (u : TWords R α n) :
    Series.map φ (b.proPush R n b' F x y u) = b.proPush S n b' F x y (Series.map φ u) :=
  b.map_lift _ _ φ x y (fun _ => b'.map_proBetti h _) _

theorem trunc_proPush {m : ℕ} (h : Bound.fin m ≤ .fin n)
    (x y : X) (u : TWords R α n) :
    trunc h (b.proPush R n b' F x y u) = b.proPush R m b' F x y (trunc h u) :=
  b.trunc_lift _ _ h x y (fun _ => b'.trunc_proBetti _ _) _

variable [Finite β]

theorem proPush_surjective (hs : Surjective (F.map (x := x) (y := y))) :
    Surjective (b.proPush R n b' F x y) := by
  intro v
  change v ∈ LinearMap.range _
  induction v using b'.betti_induction (f x) (f y) with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | smul r _ i => exact Submodule.smul_mem _ r i
  | path p =>
    obtain ⟨q,hq⟩ := hs (.of p)
    exact ⟨b.proBetti R n q, by rw [proPush_proBetti, hq, proBetti_of]⟩

end

theorem proPush_bijective (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    Bijective (b.proPush R n b' F x y) :=
  OrzechProperty.bijective_of_surjective_of_injective .id _ injective_id
    (b.proPush_surjective b' F hs)

variable [DecidableEq α]

/-- Matrix of the induced map (when invertible). -/
def proPushGL (R : Type u) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R] (n : ℕ)
    (b' : PathBasis Y α) (F : ProPathMap f)
    (hs : Surjective (F.map (x := x) (y := y))) :
    GL (Word α n) R :=
  ((isUnit_toMatrix _).mpr (b.proPush_bijective b' F hs)).unit

section
variable (b' : PathBasis Y α) (F : ProPathMap f)
  (hs : Surjective (F.map (x := x) (y := y)))

theorem proPushGL_val :
    (b.proPushGL R n b' F hs).val = toMatrix (b.proPush R n b' F x y) := rfl

theorem proPushGL_mulVec (u : TWords R α n) :
    (b.proPushGL R n b' F hs).val *ᵥ u.coeff = (b.proPush R n b' F x y u).coeff :=
  toMatrix_mulVec _ _

theorem proPushGL_proBetti (p : ProPath x y) :
    (b.proPushGL R n b' F hs).val *ᵥ (b.proBetti R n p).coeff =
      (b'.proBetti R n (F.map p)).coeff := by
  rw [proPushGL_mulVec, proPush_proBetti]

theorem map_proPushGL {φ : R →+* S} (h : Continuous φ) :
    GeneralLinearGroup.map φ (b.proPushGL R n b' F hs) =
      b.proPushGL S n b' F hs :=
  Units.ext ((toMatrix_map_iff (b.proPush R n b' F x y)
    (b.proPush S n b' F x y) φ).mpr (b.map_proPush _ _ h x y))

end

/-! ## Continuity of matrix families -/

theorem embedding_units {M : Type*} [Monoid M] [TopologicalSpace M] [T2Space M]
    [ContinuousMul M] [CompactSpace M] :
    Topology.IsEmbedding (Units.val : Mˣ → _) :=
  (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding

variable {D : Type*} [TopologicalSpace D]

theorem continuous_gl_iff (x y : X) {A : D → GL (Word α n) R} :
    Continuous A ↔ ∀ p : ProPath x y,
      Continuous (fun d => (A d).val *ᵥ (b.proBetti R n p).coeff) := by
  have : CompactSpace (Matrix (Word α n) (Word α n) R) :=
    inferInstanceAs (CompactSpace (Word α n → Word α n → R))
  constructor
  · exact fun h _ => (Units.continuous_val.comp h).matrix_mulVec continuous_const
  intro h
  rw [embedding_units.continuous_iff]
  have hc (v : TWords R α n) : Continuous (fun d => (A d).val *ᵥ v.coeff) := by
    induction v using b.betti_induction x y with
    | add v w i j =>
      change Continuous (fun d => (A d).val *ᵥ (v.coeff + w.coeff))
      simp only [mulVec_add]
      exact i.add j
    | smul r v i =>
      change Continuous (fun d => (A d).val *ᵥ (r • v.coeff))
      simp only [mulVec_smul]
      exact (continuous_const (y := r)).smul i
    | path p => simpa using h (.of p)
  apply continuous_matrix
  intro i j
  simpa [Function.comp_def] using
    (continuous_apply i).comp (hc (.ofFn (Pi.single j 1)))

end PathBasis
end

/-! ## The image of paths -/

variable {R S α β : Type u} [CommRing R] [CommRing S] {n : ℕ}

namespace Series

/-- Group of actual Betti path labels, within the principal units. -/
def magnusImage (R α : Type*) [CommRing R] (n : ℕ) : Submonoid (TWords R α n) :=
  MonoidHom.mrange (magnus R (.fin n))

@[simp] theorem magnus_mem (g : FreeGroup α) :
    magnus R (.fin n) g ∈ magnusImage R α n := ⟨g, rfl⟩

theorem magnusImage_le : magnusImage R α n ≤ principal R α (.fin n) := by
  rintro _ ⟨g,rfl⟩
  exact aug_magnus _

@[simp] theorem aug_magnusImage (a : magnusImage R α n) : aug a.val = 1 :=
  magnusImage_le a.property

theorem isUnit_magnusImage (a : magnusImage R α n) : IsUnit a.val :=
  isUnit_of_aug_one (aug_magnusImage a)

theorem inverse_mem_magnusImage {a : TWords R α n} (ha : a ∈ magnusImage R α n) :
    Ring.inverse a ∈ magnusImage R α n := by
  obtain ⟨g,rfl⟩ := ha
  exact ⟨g⁻¹, congrArg Subtype.val (map_inv (magnusPrincipal R (.fin n)) g)⟩

instance : Group (magnusImage R α n) where
  inv a := ⟨Ring.inverse a.val, inverse_mem_magnusImage a.property⟩
  inv_mul_cancel a := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_magnusImage a))

@[simp] theorem coe_magnusImage_inv (a : magnusImage R α n) :
    (a⁻¹).val = Ring.inverse a.val := rfl

def principalProdEquiv : principal R α (.fin n) × R ≃ TWords R α n where
  toFun p := p.1.val - 1 + algebraMap _ _ p.2
  invFun v := (⟨v - algebraMap _ _ (aug v) + 1, by simp⟩, aug v)
  left_inv := by rintro ⟨a,r⟩; simp
  right_inv := by intro v; simp

theorem card_principal_mul [Finite α] :
    Nat.card (principal R α (.fin n)) * Nat.card R =
      Nat.card R ^ Fintype.card (Word α n) := by
  rw [← Nat.card_prod, Nat.card_congr principalProdEquiv, Nat.card_congr coeffEquiv,
      Nat.card_fun, ← Nat.card_eq_fintype_card]

theorem card_principal [Finite α] [Finite R] :
    Nat.card (principal R α (.fin n)) =
      Nat.card R ^ (Fintype.card (Word α n) - 1) := by
  apply mul_right_cancel₀ (show Nat.card R ≠ 0 from Nat.card_pos.ne')
  rw [card_principal_mul, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]

theorem card_magnusImage_dvd [Finite α] :
    Nat.card (magnusImage R α n) ∣ Nat.card R ^ Fintype.card (Word α n) := by
  rw [← card_principal_mul]
  exact dvd_mul_of_dvd_left
    (Subgroup.card_dvd_of_injective _ (Submonoid.inclusion_injective magnusImage_le)) _

theorem card_magnusImage_le [Finite α] [Finite R] :
    Nat.card (magnusImage R α n) ≤ Nat.card R ^ Fintype.card (Word α n) :=
  Nat.le_of_dvd (pow_pos Nat.card_pos _) card_magnusImage_dvd

theorem map_mem_magnusImage (φ : R →+* S) {a : TWords R α n}
    (ha : a ∈ magnusImage R α n) : map φ a ∈ magnusImage S α n := by
  obtain ⟨g,rfl⟩ := ha
  simp

def mapImage (φ : R →+* S) : magnusImage R α n →* magnusImage S α n where
  toFun a := ⟨map φ a.val, map_mem_magnusImage φ a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)

@[simp] theorem coe_mapImage (φ : R →+* S) (a : magnusImage R α n) :
    (mapImage φ a).val = map φ a.val := rfl

theorem mapImage_surjective (φ : R →+* S) :
    Surjective (mapImage (α := α) (n := n) φ) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨⟨_,magnus_mem g⟩, Subtype.ext (map_magnus φ g)⟩

end Series

namespace PathBasis

variable (b : PathBasis X α)

@[simp] theorem betti_mem (p : πpath x y) :
    b.betti R n p ∈ magnusImage R α n :=
  magnus_mem _

theorem range_betti :
    Set.range (b.betti R n : πpath x y → _) = (magnusImage R α n : Set _) :=
  b.equiv.surjective.range_comp _

/-- Betti label in the image group. -/
def bettiLabel (R : Type u) [CommRing R] (n : ℕ) (p : πpath x y) :
    magnusImage R α n := ⟨_, b.betti_mem p⟩

@[simp] theorem coe_bettiLabel (p : πpath x y) :
    (b.bettiLabel R n p).val = b.betti R n p := rfl

theorem bettiLabel_surjective : Surjective (b.bettiLabel R n : πpath x y → _) := by
  rintro ⟨_,g,rfl⟩
  exact ⟨b.equiv.symm g, Subtype.ext (by simp [betti])⟩

@[simp] theorem bettiLabel_trans (p : πpath x y) (q : πpath y z) :
    b.bettiLabel R n (p.trans q) = b.bettiLabel R n q * b.bettiLabel R n p :=
  Subtype.ext (b.betti_trans p q)

@[simp] theorem bettiLabel_refl (x : X) : b.bettiLabel R n (.refl x) = 1 :=
  Subtype.ext (b.betti_refl x)

@[simp] theorem bettiLabel_symm (p : πpath x y) :
    b.bettiLabel R n p.symm = (b.bettiLabel R n p)⁻¹ :=
  Subtype.ext (b.betti_symm _)

@[simp] theorem mapImage_bettiLabel (φ : R →+* S) (p : πpath x y) :
    mapImage φ (b.bettiLabel R n p) = b.bettiLabel S n p :=
  Subtype.ext (b.map_betti φ _)

/-- Path action defining the connected cover of Betti labels. -/
def bettiAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => magnusImage R α n) where
  act p := Equiv.mulLeft (b.bettiLabel R n p)
  act_trans p q a := by simp

@[simp] theorem bettiAction_act (p : πpath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).act p a = b.bettiLabel R n p * a := rfl

variable [Finite α] [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem proBetti_mem (p : ProPath x y) :
    b.proBetti R n p ∈ magnusImage R α n := by
  obtain ⟨q,h⟩ := b.exists_betti_eq (R := R) (n := n) p
  rw [← h]
  exact b.betti_mem q

def proLabel (R : Type u) [CommRing R] [Finite R] [TopologicalSpace R] [DiscreteTopology R]
    (n : ℕ) (p : ProPath x y) : magnusImage R α n :=
  ⟨_, b.proBetti_mem p⟩

@[simp] theorem coe_proLabel (p : ProPath x y) :
    (b.proLabel R n p).val = b.proBetti R n p := rfl

@[fun_prop] theorem continuous_proLabel :
    Continuous (b.proLabel R n : ProPath x y → _) :=
  b.continuous_proBetti.subtype_mk _

@[simp] theorem proLabel_of (p : πpath x y) :
    b.proLabel R n (.of p) = b.bettiLabel R n p :=
  Subtype.ext (b.proBetti_of p)

@[simp] theorem proLabel_trans (p : ProPath x y) (q : ProPath y z) :
    b.proLabel R n (p.trans q) = b.proLabel R n q * b.proLabel R n p :=
  Subtype.ext (b.proBetti_trans p q)

@[simp] theorem proLabel_refl (x : X) : b.proLabel R n (.refl x) = 1 :=
  Subtype.ext (b.proBetti_refl x)

@[simp] theorem proLabel_symm (p : ProPath x y) :
    b.proLabel R n p.symm = (b.proLabel R n p)⁻¹ :=
  Subtype.ext (b.proBetti_symm p)

@[simp] theorem mapImage_proLabel [Finite S] [TopologicalSpace S] [DiscreteTopology S]
    (φ : R →+* S) (p : ProPath x y) :
    mapImage φ (b.proLabel R n p) = b.proLabel S n p :=
  Subtype.ext (b.map_proBetti continuous_of_discreteTopology p)

theorem proLabel_surjective : Surjective (b.proLabel R n : ProPath x y → _) := by
  intro a
  obtain ⟨p,rfl⟩ := b.bettiLabel_surjective (x := x) (y := y) a
  exact ⟨_, b.proLabel_of p⟩

@[simp] theorem bettiAction_proAct (p : ProPath x y) (a : magnusImage R α n) :
    (b.bettiAction R n).proAct p a = b.proLabel R n p * a := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.bettiAction R n).lc a).continuous (by fun_prop)
  · simp

theorem proPush_mem [Finite β] (b' : PathBasis Y β)
    {f : X → Y} (F : ProPathMap f) (x y : X) {a : TWords R α n}
    (h : a ∈ magnusImage R α n) :
    b.proPush R n b' F x y a ∈ magnusImage R β n := by
  obtain ⟨p,rfl⟩ : ∃ p : πpath x y, b.betti R n p = a := b.range_betti.symm.subset h
  simp

end PathBasis

namespace Series

variable [Finite α] [DecidableEq α]

/-- Left multiplication matrix of a principal unit. -/
def principalGL : principal R α (.fin n) →* GL (Word α n) R :=
  MonoidHom.toHomUnits
    (leftMatrix.toMonoidHom.comp (principal R α (.fin n)).subtype)

theorem principalGL_val (u : principal R α (.fin n)) :
    (principalGL u).val = leftMatrix u.val := rfl

theorem leftMatrix_injective :
    Injective (leftMatrix (R := R) (α := α) (n := n)) := by
  intro f g h
  have e := congrArg (fun A => A *ᵥ (1 : TWords R α n).coeff) h
  rw [leftMatrix_mulVec, leftMatrix_mulVec, mul_one, mul_one] at e
  exact coeff_injective e

theorem principalGL_injective :
    Injective (principalGL (R := R) (α := α) (n := n)) :=
  fun _ _ h => Subtype.ext (leftMatrix_injective (congrArg Units.val h))

/-- Left multiplication matrix of a Betti label. -/
def labelGL : magnusImage R α n →* GL (Word α n) R :=
  principalGL.comp (Submonoid.inclusion magnusImage_le)

theorem labelGL_val (a : magnusImage R α n) :
    (labelGL a).val = leftMatrix a.val := rfl

theorem labelGL_injective :
    Injective (labelGL (R := R) (α := α) (n := n)) :=
  principalGL_injective.comp (Submonoid.inclusion_injective _)

@[simp] theorem map_labelGL (φ : R →+* S) (a : magnusImage R α n) :
    GeneralLinearGroup.map φ (labelGL a) = labelGL (mapImage φ a) :=
  Units.ext (map_leftMatrix _ _)

end Series

namespace PathBasis

variable [Finite α] [DecidableEq α] (b : PathBasis X α)

theorem transportGL_same_eq (a : X) (p : πpath x y) :
    b.transportGL R n b a p = labelGL (b.bettiLabel R n p) :=
  Units.ext (b.transportGL_same a p)

/-- The regular action on GL via Betti labels. -/
def glAction (R : Type u) [CommRing R] (n : ℕ) :
    PathAction (fun _ : X => GL (Word α n) R) where
  act p := Equiv.mulLeft (labelGL (b.bettiLabel R n p))
  act_trans p q g := by
    change labelGL _ * g = _
    rw [bettiLabel_trans, map_mul, mul_assoc]
    rfl

@[simp] theorem glAction_act (p : πpath x y) (g : GL (Word α n) R) :
    (b.glAction R n).act p g = labelGL (b.bettiLabel R n p) * g := rfl

variable [Finite R] [TopologicalSpace R] [DiscreteTopology R]

@[simp] theorem glAction_proAct (p : ProPath x y) (g : GL (Word α n) R) :
    (b.glAction R n).proAct p g = labelGL (b.proLabel R n p) * g := by
  induction p using ProPath.induction
  · exact isClosed_eq ((b.glAction R n).lc g).continuous
      ((show Continuous (fun a => labelGL a * g) from
        continuous_of_discreteTopology).comp b.continuous_proLabel)
  · simp

variable {f : X → Y} (b' : PathBasis Y α) (F : ProPathMap f)

theorem proPushGL_transport (p : ProPath x y)
    (h : Surjective (F.map (x := w) (y := x)))
    (k : Surjective (F.map (x := w) (y := y))) :
    b.proPushGL R n b' F k * labelGL (b.proLabel R n p) =
      labelGL (b'.proLabel R n (F.map p)) * b.proPushGL R n b' F h := by
  apply b.gl_ext_pro w x
  intro q
  rw [Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    proPushGL_proBetti, labelGL_val, labelGL_val, leftMatrix_mulVec, leftMatrix_mulVec,
    coe_proLabel, coe_proLabel, ← proBetti_trans, proPushGL_proBetti, F.map_trans,
    proBetti_trans]

end PathBasis

end OAI.NumberTheory.Transcendence.Curves
