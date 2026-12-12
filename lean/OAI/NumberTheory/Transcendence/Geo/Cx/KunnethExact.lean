module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
public import OAI.NumberTheory.Transcendence.Geo.Cx.HBCExact

/-!
# Dévissage of Künneth

Varying the left input and output over LESs compatibly,
with fixed right input with flat cohomology, Künneth is
two-of-three by comparison of LESs.

In particular `fiber.kunneth_pairingLeft`,
`fiber.kunneth_pairingRight`. Also shift invariance
`Pairing.Kunneth.shiftLeft`, etc.

Supporting graded tensor API: homogeneous map on the left;
flatness.
-/

@[expose] public section
noncomputable section

open Function
open scoped TensorProduct DirectSum

namespace OAI.NumberTheory.Transcendence.Cx

variable {R : Type*} [CommRing R]
variable {i i' j k k' k'' n : ℤ}

lemma exact_lmap {S : Type*} [Semiring S]
    {ι : Type*} {A B C : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)] [∀ i, AddCommMonoid (C i)]
    [∀ i, Module S (A i)] [∀ i, Module S (B i)] [∀ i, Module S (C i)]
    {f : ∀ i, A i →ₗ[S] B i} {g : ∀ i, B i →ₗ[S] C i}
    (h : ∀ i, Exact (f i) (g i)) : Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  rw [LinearMap.exact_iff, DirectSum.ker_lmap, DirectSum.range_lmap]
  simp only [LinearMap.exact_iff.mp (h _)]

namespace GrTensor

variable {A B C D : ℤ → AddCommGrpCat}
  [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)] [∀ i, Module R (D i)]

def swapMap (R : Type*) [CommRing R]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)] (k : ℤ) :
    GrTensor R A B k →ₗ[R] GrTensor R B A k :=
  lift fun {i j} h => (mk R ((add_comm j i).trans h)).flip

variable (R)

/-- Signless swap. -/
def swap (k : ℤ) : GrTensor R A B k ≃ₗ[R] GrTensor R B A k where
  __ := swapMap R k
  invFun := swapMap R k
  left_inv z := by induction z using induction_on <;> simp_all [swapMap]
  right_inv z := by induction z using induction_on <;> simp_all [swapMap]

@[simp] lemma swap_symm : (swap R k (A := A) (B := B)).symm = swap R k := rfl

@[simp] lemma swap_mk (h : i+j=k) (x : A i) (y : B j) :
    swap R k (mk R h x y) = mk R (by omega) y x := by
  simp [swap, swapMap]

@[simp] lemma swap_swap (z : GrTensor R A B k) : swap R k (swap R k z) = z :=
  (swap R k).symm_apply_apply z

variable {R} (B)

def leftDiag (f : ∀ j, A (k - j) →ₗ[R] C (k' - j)) :
    GrTensor R A B k →ₗ[R] GrTensor R C B k' :=
  (swap R k').toLinearMap ∘ₗ DirectSum.lmap (fun j => (f j).lTensor (B j)) ∘ₗ
    (swap R k).toLinearMap

lemma leftDiag_mk (f : ∀ j, A (k - j) →ₗ[R] C (k' - j))
    (x : A (k - j)) (y : B j) :
    leftDiag B f (mk R (sub_add_cancel _ _) x y) =
      mk R (sub_add_cancel _ _) (f j x) y := by
  simp only [leftDiag, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, swap_mk]
  rw [mk_eq, ι_eq, DirectSum.lmap_lof, LinearMap.lTensor_tmul,
    ← ι_eq R (by omega), ← mk_eq, swap_mk]

lemma leftDiag_bijective {f : ∀ j, A (k - j) →ₗ[R] C (k' - j)}
    (h : ∀ j, Bijective (f j)) : Bijective (leftDiag B f) :=
  (swap R k').bijective.comp
    ((DirectSum.congrLinearEquiv (fun j =>
      (LinearEquiv.ofBijective _ (h j)).lTensor (B j))).bijective.comp (swap R k).bijective)

lemma leftDiag_exact [∀ j, Module.Flat R (B j)]
    {f : ∀ j, A (k - j) →ₗ[R] C (k' - j)}
    {g : ∀ j, C (k' - j) →ₗ[R] D (k'' - j)}
    (h : ∀ j, Exact (f j) (g j)) : Exact (leftDiag B f) (leftDiag B g) := by
  rw [leftDiag, leftDiag, LinearEquiv.postcomp_exact_iff_exact, ← LinearMap.comp_assoc,
    LinearEquiv.precomp_exact_iff_exact]
  exact (LinearEquiv.conj_exact_iff_exact _ _ _).mpr
    (exact_lmap fun j => Module.Flat.lTensor_exact _ (h j))

/-- Act with a homogeneous linear map of degree n on the left. -/
def left (f : ∀ ⦃i i'⦄, i+n=i' → A i →ₗ[R] C i') (e : k+n=k') :
    GrTensor R A B k →ₗ[R] GrTensor R C B k' :=
  leftDiag B (fun _ => f (by omega))

lemma left_mk (f : ∀ ⦃i i'⦄, i+n=i' → A i →ₗ[R] C i')
    (e : k+n=k') (h : i+j=k) (t : i+n=i') (x : A i) (y : B j) :
    left B f e (mk R h x y) = mk R (by omega) (f t x) y := by
  obtain rfl : i = k - j := by omega
  obtain rfl : i' = k' - j := by omega
  rw [left, leftDiag_mk]

lemma left_bijective (f : ∀ ⦃i i'⦄, i+n=i' → A i →ₗ[R] C i')
    (hf : ∀ i i' (t : i+n=i'), Bijective (f t))
    (e : k+n=k') : Bijective (left B f e) :=
  leftDiag_bijective B (fun _ => hf ..)

lemma map_id_right (f : ∀ i, A i →ₗ[R] C i) (k : ℤ) :
    map f (fun _ => LinearMap.id) k =
      leftDiag B (fun j => f (k - j)) := by
  apply lhom_ext
  intro i j h x y
  obtain rfl : i = k - j := by omega
  rw [leftDiag_mk, map_mk]
  rfl

/-- Act with a homogeneous linear map of degree n on the right (Koszul sign rule). -/
def right (f : ∀ ⦃i i'⦄, i+n=i' → A i →ₗ[R] C i') (e : k+n=k') :
    GrTensor R B A k →ₗ[R] GrTensor R B C k' :=
  braid R k' ∘ₗ left B f e ∘ₗ braid R k

lemma right_mk (f : ∀ ⦃i i'⦄, i+n=i' → A i →ₗ[R] C i')
    (e : k+n=k') (h : j+i=k) (t : i+n=i') (y : B j) (x : A i) :
    right B f e (mk R h y x) = sign (n*j) • mk R (by omega) y (f t x) := by
  subst i'
  simp [right, left_mk _ _ _ _ rfl, add_mul, sign_add, mul_smul, mul_comm j i]

end GrTensor

/-! ## Tensoring a linear LES -/

namespace LES.Linear

section
variable {R : Type*} [Ring R] {A B C : ℤ → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
  {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
  {δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j} {e : LES f g δ}
  [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)]

-- Helpers to bundle the maps.
def fLinear (L : e.Linear R) (i : ℤ) : A i →ₗ[R] B i where
  __ := f i
  map_smul' := L.f_smul i

def gLinear (L : e.Linear R) (i : ℤ) : B i →ₗ[R] C i where
  __ := g i
  map_smul' := L.g_smul i

def δLinear (L : e.Linear R) ⦃i j : ℤ⦄ (h : i+1=j) : C i →ₗ[R] A j where
  __ := δ h
  map_smul' := L.δ_smul h

end

variable {A B C : ℤ → AddCommGrpCat}
  {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
  {δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j} {e : LES f g δ}
  [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)]
variable (D : ℤ → AddCommGrpCat) [∀ i, Module R (D i)] [∀ i, Module.Flat R (D i)]

lemma grTensorRight (L : e.Linear R) :
    LES (fun k => (GrTensor.map L.fLinear (fun _ => LinearMap.id) k).toAddMonoidHom)
      (fun k => (GrTensor.map L.gLinear (fun _ => LinearMap.id) k).toAddMonoidHom)
      (fun {_ _} h => (GrTensor.left D L.δLinear h).toAddMonoidHom) := by
  simp only [GrTensor.map_id_right, GrTensor.left]
  exact
    { left := fun {_ _} _ => GrTensor.leftDiag_exact D (fun _ => e.left _)
      mid := fun _ => GrTensor.leftDiag_exact D (fun _ => e.mid _)
      right := fun {_ _} _ => GrTensor.leftDiag_exact D (fun _ => e.right _) }

end LES.Linear

/-! ## Compatibility of pairings with LES -/

variable {X Y Z X' Y' Z' W : Cx}

namespace LES

variable {f : ∀ i, X.H i →+ Y.H i} {g : ∀ i, Y.H i →+ Z.H i}
  {δ : ∀ ⦃i j⦄, i+1=j → Z.H i →+ X.H j}
  {f' : ∀ i, X'.H i →+ Y'.H i} {g' : ∀ i, Y'.H i →+ Z'.H i}
  {δ' : ∀ ⦃i j⦄, i+1=j → Z'.H i →+ X'.H j}

/-- Compatibility, varying the left input. (Use `Pairing.flip` to vary the right.) -/
structure PairLeft (_ : LES f g δ) (_ : LES f' g' δ')
    (p : Pairing X W X') (q : Pairing Y W Y') (r : Pairing Z W Z') : Prop where
  comm_f ⦃i j k : ℤ⦄ (h : i+j=k) (x : X.H i) (y : W.H j) :
    f' k (p.H h x y) = q.H h (f i x) y
  comm_g ⦃i j k : ℤ⦄ (h : i+j=k) (x : Y.H i) (y : W.H j) :
    g' k (q.H h x y) = r.H h (g i x) y
  comm_δ ⦃i j k i' k' : ℤ⦄ (h : i+j=k) (hi : i+1=i') (hk : k+1=k') (x : Z.H i) (y : W.H j) :
    δ' hk (r.H h x y) = p.H (by omega) (δ hi x) y

namespace PairLeft

variable [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [X'.Scalar R] [Y'.Scalar R] [Z'.Scalar R]
  [W.Scalar R]
  {e : LES f g δ} {e' : LES f' g' δ'}
  {p : Pairing X W X'} {q : Pairing Y W Y'} {r : Pairing Z W Z'}
  (m : e.PairLeft e' p q r) (L : e.Linear R)
  (flat : ∀ j, Module.Flat R (W.H j))

include m

lemma kunnethMaps [∀ j, Module.Flat R (W.H j)]
    (hp : p.Bilinear R) (hq : q.Bilinear R) (hr : r.Bilinear R) :
    (L.grTensorRight W.H).Maps e'
      (fun k => (p.kunnethMap hp k).toAddMonoidHom)
      (fun k => (q.kunnethMap hq k).toAddMonoidHom)
      (fun k => (r.kunnethMap hr k).toAddMonoidHom) where
  comm_f k := AddMonoidHom.ext (Pairing.kunnethMap_naturality (k := k) hp hq
    L.fLinear (fun _ => LinearMap.id) f' (fun h => m.comm_f h))
  comm_g k := AddMonoidHom.ext (Pairing.kunnethMap_naturality (k := k) hq hr
    L.gLinear (fun _ => LinearMap.id) g' (fun h => m.comm_g h))
  comm_δ _ _ h := by
    apply AddMonoidHom.ext
    intro z
    induction z using GrTensor.induction_on with
    | zero => simp only [map_zero]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
    | mk i j e x y =>
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
        Pairing.kunnethMap_mk, GrTensor.left_mk _ _ _ _ rfl]
      exact m.comm_δ e rfl h x y

include L flat

lemma left (hp : p.Bilinear R) (hq : q.Kunneth R) (hr : r.Kunneth R) : p.Kunneth R :=
  ⟨hp, (m.kunnethMaps L hp hq.bilinear hr.bilinear).left hq.bijective hr.bijective⟩

lemma mid (hp : p.Kunneth R) (hq : q.Bilinear R) (hr : r.Kunneth R) : q.Kunneth R :=
  ⟨hq, (m.kunnethMaps L hp.bilinear hq hr.bilinear).mid hp.bijective hr.bijective⟩

lemma right (hp : p.Kunneth R) (hq : q.Kunneth R) (hr : r.Bilinear R) : r.Kunneth R :=
  ⟨hr, (m.kunnethMaps L hp.bilinear hq.bilinear hr).right hp.bijective hq.bijective⟩

end PairLeft
end LES

namespace ShortExact

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}
  {p : Pairing X W X'} {q : Pairing Y W Y'} {r : Pairing Z W Z'}
  (s : ShortExact f g) (s' : ShortExact f' g')

lemma pairLeft (u : p.Maps q f (Hom.id W) f') (v : q.Maps r g (Hom.id W) g') :
    s.les.PairLeft s'.les p q r where
  comm_f _ _ _ h x y := by simpa using u.H h x y
  comm_g _ _ _ h x y := by simpa using v.H h x y
  comm_δ _ _ _ _ _ := s.δ_pair_left s' p q r u v

end ShortExact

namespace fiber

variable {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}
  {p : Pairing X W X'} {q : Pairing Y W Y'}

lemma pairLeft (m : p.Maps q f (Hom.id W) g) :
    (les f).PairLeft (les g) (pairingLeft p q m) p q where
  comm_f _ _ _ h x y := by
    have e : (pairingLeft p q m).Maps p (π f) (Hom.id W) (π g) := by
      intro i j k h x y; rfl
    simpa using e.H h x y
  comm_g _ _ _ h x y := by simpa using m.H h x y
  comm_δ _ _ _ _ _ h hi hk x y := (pairingLeft_δ p q m hi hk h x y).symm

variable [X.Scalar R] [Y.Scalar R] [X'.Scalar R] [Y'.Scalar R] [W.Scalar R]
  [Fact (f.Linear R)] [Fact (g.Linear R)]

lemma kunneth_pairingLeft (m : p.Maps q f (Hom.id W) g)
    (flat : ∀ j, Module.Flat R (W.H j)) (hp : p.Kunneth R) (hq : q.Kunneth R) :
    (pairingLeft p q m).Kunneth R :=
  (pairLeft m).left linear_les flat (bilinear_pairingLeft p q m hp.bilinear hq.bilinear) hp hq

lemma kunneth_pairingRight
    {p : Pairing W X X'} {q : Pairing W Y Y'} (m : p.Maps q (Hom.id W) f g)
    (flat : ∀ j, Module.Flat R (W.H j)) (hp : p.Kunneth R) (hq : q.Kunneth R) :
    (pairingRight p q m).Kunneth R :=
  (kunneth_pairingLeft m.flip flat hp.flip hq.flip).flip

end fiber

/-! ## Shift invariance -/

namespace Pairing
open shift

variable {p : Pairing X Y Z}

section
variable {R : Type*} [Ring R] [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

@[simp] lemma shiftLeft_bilinear_iff : (p.shiftLeft n).Bilinear R ↔ p.Bilinear R := by
  refine ⟨fun hp => ⟨?_, ?_⟩, fun h => h.shiftLeft n⟩
  · intro i j k h r x y
    obtain ⟨i, rfl⟩ : ∃ a, i = a+n := ⟨_, (sub_add_cancel i n).symm⟩
    obtain rfl : k = (i+j)+n := by omega
    exact hp.left rfl r (shift.mk rfl x) y
  · intro i j k h r x y
    obtain ⟨i, rfl⟩ : ∃ a, i = a+n := ⟨_, (sub_add_cancel i n).symm⟩
    obtain rfl : k = (i+j)+n := by omega
    exact hp.right rfl r (shift.mk rfl x) y

lemma flip_bilinear_iff : p.flip.Bilinear R ↔ p.Bilinear R :=
  ⟨fun h => p.flip_flip ▸ h.flip, Bilinear.flip⟩

@[simp] lemma shiftRight_bilinear_iff : (p.shiftRight n).Bilinear R ↔ p.Bilinear R := by
  rw [shiftRight, flip_bilinear_iff, shiftLeft_bilinear_iff, flip_bilinear_iff]

end

variable [X.Scalar R] [Y.Scalar R] [Z.Scalar R]

lemma bijective_kunnethMap_shiftLeft_iff (hp : p.Bilinear R) (e : k+n=k') :
    Bijective ((p.shiftLeft n).kunnethMap (hp.shiftLeft n) k) ↔
      Bijective (p.kunnethMap hp k') := by
  let t ⦃i i' : ℤ⦄ (h : i+n=i') : (X.shift n).H i →ₗ[R] X.H i' :=
    { HEquiv X h with map_smul' := HEquiv_smul h }
  have bt := GrTensor.left_bijective Y.H t (fun _ _ h => (HEquiv X h).bijective) e
  have sq :
      (HEquiv Z e) ∘ ((p.shiftLeft n).kunnethMap (hp.shiftLeft n) k) =
      (p.kunnethMap hp k') ∘ GrTensor.left Y.H t e := by
    funext z
    simp only [comp_apply]
    induction z using GrTensor.induction_on with
    | zero => simp
    | add _ _ hx hy => simp [hx, hy]
    | mk _ _ h =>
      rw [kunnethMap_mk, GrTensor.left_mk _ _ _ _ rfl, kunnethMap_mk,
        HEquiv_shiftLeft p e h rfl]; rfl
  rw [← Bijective.of_comp_iff' (HEquiv Z e).bijective, sq, Bijective.of_comp_iff _ bt]

lemma Kunneth.shiftLeft (hp : p.Kunneth R) (n : ℤ) : (p.shiftLeft n).Kunneth R :=
  ⟨hp.bilinear.shiftLeft n, fun _ =>
    (bijective_kunnethMap_shiftLeft_iff hp.bilinear rfl).mpr (hp.bijective _)⟩

lemma Kunneth.shiftRight (hp : p.Kunneth R) (n : ℤ) : (p.shiftRight n).Kunneth R :=
  (hp.flip.shiftLeft n).flip

@[simp] lemma shiftLeft_kunneth_iff : (p.shiftLeft n).Kunneth R ↔ p.Kunneth R := by
  refine ⟨fun hp => ?_, fun h => h.shiftLeft n⟩
  have b := shiftLeft_bilinear_iff.mp hp.bilinear
  exact ⟨b, fun k => (bijective_kunnethMap_shiftLeft_iff b
    (sub_add_cancel k n)).mp (hp.bijective _)⟩

@[simp] lemma shiftRight_kunneth_iff : (p.shiftRight n).Kunneth R ↔ p.Kunneth R := by
  simp [shiftRight]

end Pairing
end OAI.NumberTheory.Transcendence.Cx
