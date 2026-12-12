module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing

/-!
# Degree change and shift

`(X.shift n).E i` is definitionally `X.E (i+n)`. However, use `shift.val`,
`shift.mk` rather than quietly exploiting the definitional equality:
that way rewriting and the simplifier know which complex each term belongs to.
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {i j k l : ℤ}
  {R S : Type*} [Ring R] [Ring S]

/-! ## Degree transports -/

def reindex (X : Cx) (h : i = j) : X.E i →+ X.E j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindex_refl (x : X.E i) : X.reindex rfl x = x := rfl
@[simp] lemma reindex_reindex (g : j = k) (h : i = j) (x : X.E i) :
    X.reindex g (X.reindex h x) = X.reindex (h.trans g) x := by subst j k; rfl
lemma bijective_reindex (h : i = j) : Function.Bijective (X.reindex h) := by
  subst j; exact Function.bijective_id
@[simp] lemma reindex_eq_zero (h : i = j) (x : X.E i) :
    X.reindex h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindex_smul [X.Scalar R] (h : i = j) (r : R) (x : X.E i) :
    X.reindex h (r • x) = r • X.reindex h x := by subst j; rfl

@[simp] lemma d_reindex (g : j+1=k) (h : i=j) (x : X.E i) :
    X.d g (X.reindex h x) = X.d (by omega) x := by subst i; rfl
@[simp] lemma reindex_d (g : j=k) (h : i+1=j) (x : X.E i) :
    X.reindex g (X.d h x) = X.d (by omega) x := by subst k; rfl
@[simp] lemma cycle_reindex (h : i=j) (x : X.E i) :
    X.Cycle (X.reindex h x) ↔ X.Cycle x := by subst i; rfl
@[simp] lemma bdry_reindex (h : i=j) (x : X.E i) :
    X.Bdry (X.reindex h x) ↔ X.Bdry x := by subst i; rfl

@[simp] lemma Hom.f_reindex (f : X ⟶ₖ Y) (h : i=j) (x : X.E i) :
    f.f j (X.reindex h x) = Y.reindex h (f.f i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindex_f (h : k=l) (g : i+j=k) (x : X.E i) (y : Y.E j) :
    Z.reindex h (p.f g x y) = p.f (by omega) x y := by subst l; rfl
@[simp] lemma f_reindex_left (h : l+j=k) (g : i=l) (x : X.E i) (y : Y.E j) :
    p.f h (X.reindex g x) y = p.f (by omega) x y := by subst i; rfl
@[simp] lemma f_reindex_right (h : i+l=k) (g : j=l) (x : X.E i) (y : Y.E j) :
    p.f h x (Y.reindex g y) = p.f (by omega) x y := by subst j; rfl
end Pairing

def reindexH (X : Cx) (h : i = j) : X.H i →+ X.H j := by
  subst j; exact AddMonoidHom.id _

@[simp] lemma reindexH_refl (x : X.H i) : X.reindexH rfl x = x := rfl
@[simp] lemma reindexH_reindexH (g : j = k) (h : i = j) (x : X.H i) :
    X.reindexH g (X.reindexH h x) = X.reindexH (h.trans g) x := by subst j k; rfl
lemma bijective_reindexH (h : i = j) : Function.Bijective (X.reindexH h) := by
  subst j; exact Function.bijective_id
@[simp] lemma reindexH_eq_zero (h : i = j) (x : X.H i) :
    X.reindexH h x = 0 ↔ x = 0 := by subst j; rfl
@[simp] lemma reindexH_smul [X.Scalar R] (h : i = j) (r : R) (x : X.H i) :
    X.reindexH h (r • x) = r • X.reindexH h x := by subst j; rfl

@[simp] lemma Hom.H_reindexH (f : X ⟶ₖ Y) (h : i=j) (x : X.H i) :
    f.H j (X.reindexH h x) = Y.reindexH h (f.H i x) := by subst j; rfl

namespace Pairing
variable (p : Pairing X Y Z)

@[simp] lemma reindexH_H (h : k=l) (g : i+j=k) (x : X.H i) (y : Y.H j) :
    Z.reindexH h (p.H g x y) = p.H (by omega) x y := by subst l; rfl
@[simp] lemma H_reindexH_left (h : l+j=k) (g : i=l) (x : X.H i) (y : Y.H j) :
    p.H h (X.reindexH g x) y = p.H (by omega) x y := by subst i; rfl
@[simp] lemma H_reindexH_right (h : i+l=k) (g : j=l) (x : X.H i) (y : Y.H j) :
    p.H h x (Y.reindexH g y) = p.H (by omega) x y := by subst j; rfl
end Pairing

lemma cl_reindex (h : i=j) (x : X.E i) :
    X.cl (X.reindex h x) = X.reindexH h (X.cl x) := by subst j; rfl

@[simp] lemma reindexH_cl (h : i=j) (x : X.E i) :
    X.reindexH h (X.cl x) = X.cl (X.reindex h x) := (cl_reindex h x).symm

/-! ## Shift -/

@[implicit_reducible] def shift (X : Cx) (n : ℤ) : Cx where
  E i := X.E (i+n)
  d h := sign n • X.d (by omega)
  d_d _ _ _ := by simp

variable {n : ℤ}

instance [X.Scalar R] : (X.shift n).Scalar R where
  inst i := inferInstanceAs (Module R (X.E (i+n)))
  d_smul {i j} h r x := by
    change X.E (i+n) at x
    change sign n • X.d (by omega : (i+n)+1=j+n) (r • x) = _
    rw [d_smul, smul_comm]
    rfl

namespace shift

def val : (X.shift n).E i →+ X.E (i+n) := AddMonoidHom.id _

def mk (h : i+n=j) : X.E j →+ (X.shift n).E i := X.reindex h.symm

lemma bijective_val :
    Function.Bijective (val (X := X) (n := n) (i := i)) := Function.bijective_id

@[simp] lemma val_mk (h : i+n=j) (x : X.E j) : val (mk h x) = X.reindex h.symm x := rfl
@[simp] lemma mk_val (x : (X.shift n).E i) : mk rfl (val x) = x := rfl

@[ext]
lemma ext {x y : (X.shift n).E i} (h : val x = val y) : x = y := h

@[simp] lemma val_smul [X.Scalar R] (r : R) (x : (X.shift n).E i) :
    val (r • x) = r • val x := rfl
@[simp] lemma mk_smul [X.Scalar R] (h : i+n=j) (r : R) (x : X.E j) :
    mk h (r • x) = r • mk h x := by subst j; rfl

@[simp] lemma val_reindex (h : i=j) (x : (X.shift n).E i) :
    val ((X.shift n).reindex h x) = X.reindex (by omega) (val x) := by subst i; rfl

@[simp] lemma val_d (h : i+1=j) (x : (X.shift n).E i) :
    val ((X.shift n).d h x) = sign n • X.d (by omega) (val x) := rfl

@[simp] lemma cycle_val (x : (X.shift n).E i) :
    X.Cycle (val x) ↔ (X.shift n).Cycle x := by
  rw [cycle_iff (by omega : i+n+1=(i+1)+n)]
  apply Iff.symm
  unfold Cycle
  rw [← bijective_val.1.eq_iff, val_d, map_zero, sign_smul_eq_zero]

@[simp] lemma cycle_mk (h : i+n=j) (x : X.E j) :
    (X.shift n).Cycle (mk h x) ↔ X.Cycle x := by rw [← cycle_val]; simp

@[simp] lemma bdry_val (x : (X.shift n).E i) :
    X.Bdry (val x) ↔ (X.shift n).Bdry x := by
  have g : (i-1)+n=i+n-1 := by omega
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨sign n • mk g y, bijective_val.1 ?_⟩
    rw [map_zsmul, map_zsmul, val_d]
    simpa
  · rintro ⟨y,rfl⟩
    rw [val_d]
    exact (bdry_d ..).zsmul _

def forward (h : i+n=j) : (X.shift n).H i →+ X.H j :=
  (X.shift n).desc (fun x => X.reindexH h (X.cl (val x)))
    (by intro x y hx hy; simp [hx,hy])
    (fun x hx => by
      have b := (bdry_val x).mpr hx
      rw [(cl_eq_zero b.cycle).mpr b, map_zero])

lemma forward_cl (h : i+n=j) {x : (X.shift n).E i} (hx : (X.shift n).Cycle x) :
    forward h ((X.shift n).cl x) = X.reindexH h (X.cl (val x)) := desc_cl _ _ _ hx

def HEquiv (X : Cx) (h : i+n=j) : (X.shift n).H i ≃+ X.H j :=
  AddEquiv.ofBijective (forward h) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      rw [forward_cl _ hx, reindexH_eq_zero, cl_eq_zero ((cycle_val x).mpr hx), bdry_val, cl_eq_zero hx]
      exact id
    · intro a
      obtain ⟨x,hx,rfl⟩ := cl_surj a
      exact ⟨(X.shift n).cl (mk h x), by rw [forward_cl _ (by simp [hx])]; simp⟩)

@[simp] lemma HEquiv_cl (h : i+n=j) {x : (X.shift n).E i} (hx : (X.shift n).Cycle x) :
    HEquiv X h ((X.shift n).cl x) = X.reindexH h (X.cl (val x)) := forward_cl _ hx

@[simp] lemma HEquiv_symm_cl (h : i+n=j) {x : X.E j} (hx : X.Cycle x) :
    (HEquiv X h).symm (X.cl x) = (X.shift n).cl (mk h x) :=
  (HEquiv X h).injective (by simp [hx])

@[simp] lemma HEquiv_smul [X.Scalar R] (h : i+n=j) (r : R) (a : (X.shift n).H i) :
    HEquiv X h (r • a) = r • HEquiv X h a := by
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  rw [← cl_smul _ hx, HEquiv_cl _ (hx.smul r), HEquiv_cl _ hx, val_smul,
    cl_smul _ ((cycle_val _).mpr hx), reindexH_smul]

@[simp] lemma reindexH_HEquiv (g : j=k) (h : i+n=j) (a : (X.shift n).H i) :
    X.reindexH g (HEquiv X h a) = HEquiv X (by omega) a := by subst k; rfl

instance [Subsingleton (X.E (i+n))] : Subsingleton ((X.shift n).E i) :=
  inferInstanceAs (Subsingleton (X.E (i+n)))

end shift

lemma IsGE.shift {b : ℤ} (h : X.IsGE b) (n : ℤ) : (X.shift n).IsGE (b-n) :=
  fun i _ => h (i+n) (by omega)

lemma IsLE.shift {b : ℤ} (h : X.IsLE b) (n : ℤ) : (X.shift n).IsLE (b-n) :=
  fun i _ => h (i+n) (by omega)

namespace Hom
open Cx.shift

def shift (f : X ⟶ₖ Y) (n : ℤ) : X.shift n ⟶ₖ Y.shift n where
  f i := f.f (i+n)
  comm {i j} h x := by
    change sign n • Y.d (by omega : (i+n)+1=j+n) (f.f _ x) =
      f.f _ (sign n • X.d _ x)
    rw [f.comm, map_zsmul]

@[simp] lemma val_shift (f : X ⟶ₖ Y) (x : (X.shift n).E i) :
    val ((f.shift n).f i x) = f.f _ (val x) := rfl

@[simp] lemma HEquiv_shift (f : X ⟶ₖ Y) (h : i+n=j) (a : (X.shift n).H i) :
    HEquiv Y h ((f.shift n).H i a) = f.H j (HEquiv X h a) := by
  obtain ⟨x,hx,rfl⟩ := cl_surj a
  simp [hx]

@[simp] lemma shift_id : (id X).shift n = id _ := rfl
@[simp] lemma shift_comp (g : Y ⟶ₖ Z) (f : X ⟶ₖ Y) :
    (g.comp f).shift n = (g.shift n).comp (f.shift n) := rfl
@[simp] lemma shift_zero : (0 : X ⟶ₖ Y).shift n = 0 := rfl
@[simp] lemma shift_add (f g : X ⟶ₖ Y) : (f + g).shift n = f.shift n + g.shift n := rfl

lemma Semilinear.shift [X.Scalar R] [Y.Scalar S] {σ : R →+* S}
    {f : X ⟶ₖ Y} (hf : f.Semilinear σ) (n : ℤ) : (f.shift n).Semilinear σ :=
  fun i => hf (i+n)

lemma Linear.shift [X.Scalar R] [Y.Scalar R]
    {f : X ⟶ₖ Y} (hf : f.Linear R) (n : ℤ) : (f.shift n).Linear R :=
  fun i => hf (i+n)

lemma bijective_shift_H_iff (f : X ⟶ₖ Y) (h : i+n=j) :
    Function.Bijective ((f.shift n).H i) ↔ Function.Bijective (f.H j) := by
  rw [← Function.Bijective.of_comp_iff' (HEquiv Y h).bijective,
    ← Function.Bijective.of_comp_iff _ (HEquiv X h).bijective]
  simp only [Function.comp_def, HEquiv_shift]

@[simp] lemma qiso_shift (f : X ⟶ₖ Y) : (f.shift n).Qiso ↔ f.Qiso :=
  ⟨fun h i => (f.bijective_shift_H_iff (sub_add_cancel i n)).mp (h _),
   fun h _ => (f.bijective_shift_H_iff rfl).mpr (h _)⟩

end Hom

/-! ## Shift of pairings -/

namespace Pairing
open Cx.shift

def shiftLeft (p : Pairing X Y Z) (n : ℤ) : Pairing (X.shift n) Y (Z.shift n) where
  f h := biAdd (fun x y => shift.mk rfl (p.f (by omega) (val x) y)) (by simp) (by simp)
  leibniz {i j k i' j' k'} h hi hj hk x y := by
    ext
    simp only [biAdd_apply, map_add, map_zsmul, val_d, val_mk, reindex_refl]
    rw [p.leibniz _ (by omega : (i+n)+1 = i'+n) hj, sign_add]
    simp only [smul_add, AddMonoidHom.smul_apply]
    rw [mul_comm (sign i), mul_smul, sign_smul_sign_smul]

@[simp] lemma val_shiftLeft (p : Pairing X Y Z) (h : i+j=k)
    (x : (X.shift n).E i) (y : Y.E j) :
    val ((p.shiftLeft n).f h x y) = p.f (by omega) (val x) y :=
  rfl

def shiftRight (p : Pairing X Y Z) (n : ℤ) : Pairing X (Y.shift n) (Z.shift n) :=
  (p.flip.shiftLeft n).flip

@[simp] lemma val_shiftRight (p : Pairing X Y Z) (h : i+j=k)
    (x : X.E i) (y : (Y.shift n).E j) :
    val ((p.shiftRight n).f h x y) =
      sign (n*i) • p.f (by omega) x (val y) := by
  rw [shiftRight, flip_f_apply, map_zsmul, val_shiftLeft, flip_f_apply,
    add_mul, sign_add, mul_comm j i, mul_smul, sign_smul_sign_smul]

lemma Bilinear.shiftLeft [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
    {p : Pairing X Y Z} (hp : p.Bilinear R) (n : ℤ) : (p.shiftLeft n).Bilinear R := by
  constructor
  · intro i j k h r x y; ext; simp; rw [hp.left]
  · intro i j k h r x y; ext; simp; rw [hp.right]

lemma Bilinear.shiftRight [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
    {p : Pairing X Y Z} (hp : p.Bilinear R) (n : ℤ) : (p.shiftRight n).Bilinear R :=
  (hp.flip.shiftLeft n).flip

lemma HEquiv_shiftLeft (p : Pairing X Y Z) {a b : ℤ} (w : k+n=b) (h : i+j=k) (g : i+n=a)
    (x : (X.shift n).H i) (y : Y.H j) :
    HEquiv Z w ((p.shiftLeft n).H h x y) = p.H (by omega) (HEquiv X g x) y := by
  subst a b
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  simp [hx,hy]

lemma HEquiv_shiftRight (p : Pairing X Y Z) {a b : ℤ} (w : k+n=b) (h : i+j=k) (g : j+n=a)
    (x : X.H i) (y : (Y.shift n).H j) :
    HEquiv Z w ((p.shiftRight n).H h x y) =
      sign (n*i) • p.H (by omega) x (HEquiv Y g y) := by
  subst a b
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  simp [hx,hy]

end Pairing

/-! ## Isomorphisms -/

namespace Hom

def inverse (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) : Y ⟶ₖ X where
  f i := (AddEquiv.ofBijective (f.f i) (h i)).symm.toAddMonoidHom
  comm {i j} g x := by
    have hh i (x : Y.E i) :
        f.f i ((AddEquiv.ofBijective (f.f i) (h i)).symm.toAddMonoidHom x) = x :=
      (AddEquiv.ofBijective (f.f i) (h i)).apply_symm_apply _
    apply (h j).1
    rw [← f.comm, hh, hh]

@[simp] lemma f_inverse_apply (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) (x : Y.E i) :
    f.f i ((f.inverse h).f i x) = x :=
  (AddEquiv.ofBijective (f.f i) (h i)).apply_symm_apply _
@[simp] lemma inverse_f_apply (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) (x : X.E i) :
    (f.inverse h).f i (f.f i x) = x :=
  (AddEquiv.ofBijective (f.f i) (h i)).symm_apply_apply _

lemma Linear.inverse [X.Scalar R] [Y.Scalar R] {f : X ⟶ₖ Y} (hf : f.Linear R)
    (h : ∀ i, Function.Bijective (f.f i)) : (f.inverse h).Linear R := by
  intro i r x
  apply (h i).1
  simp [hf.map_smul]

def toIso {Y : Cx.{u}} (f : X ⟶ₖ Y) (h : ∀ i, Function.Bijective (f.f i)) : X ≅ Y where
  hom := f
  inv := f.inverse h
  hom_inv_id := ext fun _ => inverse_f_apply f h
  inv_hom_id := ext fun _ => f_inverse_apply f h

end Hom

section
variable {Y : Cx.{u}}

@[simp] lemma iso_hom_inv_apply (e : X ≅ Y) (x : X.E i) :
    e.inv.f i (e.hom.f i x) = x :=
  congrArg (fun f => f.f i x) e.hom_inv_id

@[simp] lemma iso_inv_hom_apply (e : X ≅ Y) (y : Y.E i) :
    e.hom.f i (e.inv.f i y) = y :=
  iso_hom_inv_apply e.symm y

lemma iso_bijective (e : X ≅ Y) (i : ℤ) : Function.Bijective (e.hom.f i) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, iso_hom_inv_apply e, iso_inv_hom_apply e⟩

lemma iso_qiso (e : X ≅ Y) : e.hom.Qiso := Hom.qiso_of_bijective _ (iso_bijective e)

lemma linear_iso_inv [X.Scalar R] [Y.Scalar R] (e : X ≅ Y) (h : e.hom.Linear R) :
    e.inv.Linear R := by
  intro i r y
  apply (iso_bijective e i).1
  simp [h.map_smul]

end

/-! ## Canonical isos of shifts -/

open shift

def shiftZero (X : Cx) : X.shift 0 ≅ X where
  hom := {
    f i := (X.reindex (add_zero i)).comp val
    comm _ _ := by simp }
  inv := {
    f i := shift.mk (add_zero i)
    comm _ _ := by ext; simp }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[simp] lemma shiftZero_hom_f : X.shiftZero.hom.f i = (X.reindex (add_zero i)).comp val := rfl
@[simp] lemma shiftZero_inv_f : X.shiftZero.inv.f i = shift.mk (add_zero i) := rfl

def shiftAdd (X : Cx) {m n k : ℤ} (h : m+n=k) :
    (X.shift m).shift n ≅ X.shift k where
  hom := {
    f i := (shift.mk (by omega)).comp (val.comp val)
    comm _ _ := by ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  inv := {
    f i := (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val))
    comm _ _ := by ext; simp [← h, sign_add, mul_smul, smul_comm (sign m) (sign n)] }
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

variable {m : ℤ}

@[simp] lemma shiftAdd_hom_f (h : m+n=k) :
    (X.shiftAdd h).hom.f i = (shift.mk (by omega)).comp (val.comp val) := rfl
@[simp] lemma shiftAdd_inv_f (h : m+n=k) :
    (X.shiftAdd h).inv.f i =
      (shift.mk rfl).comp ((shift.mk rfl).comp ((X.reindex (by omega)).comp val)) := rfl

@[simp] lemma linear_shiftAdd_hom [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftAdd_inv [X.Scalar R] (h : m+n=k) :
    (X.shiftAdd h).inv.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_hom [X.Scalar R] :
    X.shiftZero.hom.Linear R := by intro i r x; simp
@[simp] lemma linear_shiftZero_inv [X.Scalar R] :
    X.shiftZero.inv.Linear R := by intro i r x; simp

end OAI.NumberTheory.Transcendence.Cx
