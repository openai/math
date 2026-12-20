module

public import OAI.NumberTheory.RankCircuits.Place
import OAI.LinearAlgebra.TensorProduct.Induction

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open scoped TensorProduct NumberField
open Module

abbrev Over (K R : Type*) [Field K] [CommRing R] := R ⊗[ℤ] 𝓞 K

namespace Over

variable {K R S T ι : Type*} [Field K] [CommRing R] [CommRing S] [CommRing T]


variable (K) in
@[expose] def ofL : R →+* Over K R := algebraMap R (Over K R)

variable (R) in
def ofR : 𝓞 K →+* Over K R :=
  Algebra.TensorProduct.includeRight.toRingHom

def lift (f : R →+* S) (g : 𝓞 K →+* S) : Over K R →+* S :=
  (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom fun _ _ =>
    Commute.all _ _).toRingHom

lemma ofL_apply (x : R) : ofL K x = x ⊗ₜ 1 := by rfl
lemma ofR_apply (x : 𝓞 K) : ofR R x = 1 ⊗ₜ x := by rfl

@[simp] lemma lift_tmul (f : R →+* S) (g : 𝓞 K →+* S) (x y) :
    lift f g (x ⊗ₜ y) = f x * g y := by simp [lift]

@[simp] lemma lift_ofL (f : R →+* S) (g : 𝓞 K →+* S) (x) :
    lift f g (ofL K x) = f x := by simp [ofL_apply]

@[simp] lemma lift_ofR (f : R →+* S) (g : 𝓞 K →+* S) (y) :
    lift f g (ofR R y) = g y := by simp [ofR_apply]

lemma ofL_mul_ofR (x : R) (y : 𝓞 K) : ofL K x * ofR R y = x ⊗ₜ y := by
  simp [ofL_apply,ofR_apply]

def map (f : R →+* S) : Over K R →+* Over K S :=
  lift ((ofL K).comp f) (ofR S)


@[simp] lemma map_ofL (f : R →+* S) (x : R) : map f (ofL K x) = ofL K (f x) := by
  simp [map]

@[simp] lemma map_ofR (f : R →+* S) (y : 𝓞 K) : map f (ofR R y) = ofR S y := by
  simp [map]

@[simp] lemma map_tmul (f : R →+* S) (x : R) (y : 𝓞 K) :
    map f (x ⊗ₜ y) = f x ⊗ₜ y := by simp [map, ofL_mul_ofR]

lemma map_map (f : R →+* S) (g : S →+* T) (x : Over K R) :
    map g (map f x) = map (g.comp f) x := by
  induction x using TensorProduct.inductionWithZero <;> simp_all

@[simp] lemma map_id (x : Over K R) : map (RingHom.id _) x = x := by
  induction x using TensorProduct.inductionWithZero <;> simp_all

variable (b : Basis ι ℤ (𝓞 K))

def coord (i : ι) : Over K R →ₗ[R] R := (b.baseChange R).coord i

lemma coord_apply (i) (x : Over K R) :
    coord b i x = (b.baseChange R).repr x i := by rfl

lemma ext {x y : Over K R} (h : ∀ i, coord b i x = coord b i y) : x = y :=
  (b.baseChange R).repr.injective (Finsupp.ext h)

@[simp] lemma coord_tmul (i) (x : R) (y : 𝓞 K) :
    coord b i (x ⊗ₜ y) = x * (b.repr y i : R) := by
  rw [coord_apply,Basis.baseChange_repr_tmul,zsmul_eq_mul,mul_comm]


@[simp] lemma coord_ofR (i) (y : 𝓞 K) :
    coord b i (ofR R y) = (b.repr y i : R) := by simp [ofR_apply]

@[simp] lemma coord_ofL_mul (i) (r : R) (x : Over K R) :
    coord b i (ofL K r * x) = r * coord b i x := by
  rw [ofL, ← Algebra.smul_def,map_smul,smul_eq_mul]

@[simp] lemma coord_map (i) (f : R →+* S) (x : Over K R) :
    coord b i (map f x) = f (coord b i x) := by
  induction x using TensorProduct.inductionWithZero <;> simp_all

lemma surj [Finite ι] (c : ι → R) : ∃ x, ∀ i, coord b i x = c i := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨x,h⟩ := (b.baseChange R).equivFun.surjective c
  exact ⟨x,fun i => by simpa [coord_apply] using congrFun h i⟩

lemma expand [Fintype ι] (x : Over K R) :
    ∑ i, ofL K (coord b i x) * ofR R (b i) = x := by
  simpa only [Basis.baseChange_apply, coord_apply,ofR_apply,ofL, ← Algebra.smul_def]
    using (b.baseChange R).sum_repr x


lemma ofL_dvd [Finite ι] (r : R) (x : Over K R) :
    ofL K r ∣ x ↔ ∀ i, r ∣ coord b i x := by
  constructor
  · rintro ⟨x,rfl⟩
    simp
  · intro h
    choose c hc using h
    obtain ⟨y,hy⟩ := surj b c
    exact ⟨y,ext b (fun i => by rw [coord_ofL_mul,hy,hc])⟩

variable {α : Type*} [NumberField K]

private lemma pi_bijective : Function.Bijective
    (RingHom.pi (fun a : α => map (K := K) (Pi.evalRingHom (fun _ => R) a))) := by
  let b := Module.Free.chooseBasis ℤ (𝓞 K)
  constructor
  · intro x y h
    apply ext b
    intro i
    ext a
    have ha : map (Pi.evalRingHom _ a) x = map (Pi.evalRingHom _ a) y := congrFun h a
    replace ha := congrArg (coord b i) ha
    rw [coord_map,coord_map] at ha
    exact ha
  · intro x
    obtain ⟨y,hy⟩ := surj b (fun i a => coord b i (x a))
    refine ⟨y,funext fun a => ext b (fun i => ?_)⟩
    change coord b i (map _ y) = _
    rw [coord_map,hy]
    rfl

variable (K R α) in
def pi : Over K (α → R) ≃+* (α → Over K R) :=
  RingEquiv.ofBijective _ pi_bijective


lemma pi_apply (x : Over K (α → R)) (a : α) :
    (pi K R α) x a = map (Pi.evalRingHom _ a) x := by rfl

@[simp] lemma coord_pi_symm (x : α → Over K R) (i) :
    coord b i ((pi K R α).symm x) = fun a => coord b i (x a) := by
  obtain ⟨y,rfl⟩ := (pi K R α).surjective x
  ext a
  rw [RingEquiv.symm_apply_apply,pi_apply,coord_map]
  rfl

/-- ℤ-linear base change -/
def lmap (f : R →+ S) : Over K R →+ Over K S :=
  (TensorProduct.map f.toIntLinearMap (.id : 𝓞 K →ₗ[ℤ] 𝓞 K)).toAddMonoidHom

omit [NumberField K] in
@[simp] lemma lmap_tmul (f : R →+ S) (x : R) (y : 𝓞 K) :
    lmap f (x ⊗ₜ y) = f x ⊗ₜ y := by simp [lmap]

omit [NumberField K] in
@[simp] lemma coord_lmap (f : R →+ S) (x : Over K R) (i) :
    coord b i (lmap f x) = f (coord b i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul r y =>
    rw [lmap_tmul,coord_tmul,coord_tmul,mul_comm,mul_comm r,
      ← zsmul_eq_mul, ← zsmul_eq_mul,map_zsmul]
  | _ => simp_all

end Over

end OAI.NumberTheory.RankCircuits
