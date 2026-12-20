module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Total cohomology algebra and its even part
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u

variable {k R : Type} [CommRing k] [CommRing R]
variable (H : Coh.{u} k R) (X : SchFT k) {i j n : ℤ}

/-- The total group. -/
def Total : Type u := DirectSum ℤ (H.g X)

instance : AddCommGroup (H.Total X) :=
  inferInstanceAs (AddCommGroup (DirectSum ℤ (H.g X)))

instance : Module R (H.Total X) :=
  inferInstanceAs (Module R (DirectSum ℤ (H.g X)))

def incl (i : ℤ) : H.g X i →ₗ[R] H.Total X :=
  DirectSum.lof ..

def proj (i : ℤ) : H.Total X →ₗ[R] H.g X i :=
  DirectSum.component ..

@[simp] lemma proj_incl (x : H.g X i) :
    H.proj X i (H.incl X i x) = x :=
  (DirectSum.component.of ..).trans <| dite_eq_left rfl

@[simp] lemma proj_incl_ne (h : i ≠ j) (x : H.g X i) :
    H.proj X j (H.incl X i x) = 0 :=
  (DirectSum.component.of ..).trans <| dite_eq_right h

lemma incl_injective (i : ℤ) : Injective (H.incl X i) :=
  LeftInverse.injective (H.proj_incl X)

variable {H X} in
@[ext] lemma Total.ext {x y : H.Total X} (h : ∀ i, H.proj X i x = H.proj X i y) :
    x = y :=
  DFinsupp.ext h

variable {H X} in
@[elab_as_elim] lemma Total.induction {motive : H.Total X → Prop} (x : H.Total X)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (incl : ∀ i x, motive (H.incl X i x)) :
    motive x :=
  DirectSum.induction_on x zero incl add

def totalLift {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ∀ i, H.g X i →ₗ[R] M) : H.Total X →ₗ[R] M :=
  DirectSum.toModule R _ _ f

@[simp] lemma totalLift_incl {M : Type*} [AddCommMonoid M] [Module R M]
    (f : ∀ i, H.g X i →ₗ[R] M) (x : H.g X i) :
    H.totalLift X f (H.incl X i x) = f i x :=
  DirectSum.toModule_lof ..

def mulLin : H.Total X →ₗ[R] H.Total X →ₗ[R] H.Total X :=
  H.totalLift X fun i =>
    (H.totalLift X fun j => ((H.cup X rfl).compr₂ (H.incl X (i+j))).flip).flip

instance : One (H.Total X) := ⟨H.incl X 0 (H.one X)⟩

instance : NonUnitalNonAssocRing (H.Total X) where
  mul x := H.mulLin X x
  zero_mul x := by
    change H.mulLin X 0 x = 0
    rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero (H.mulLin X x)
  left_distrib x y z := map_add (H.mulLin X x) y z
  right_distrib x y z := LinearMap.congr_fun (map_add (H.mulLin X) x y) z

@[simp] lemma incl_one : H.incl X 0 (H.one X) = 1 := rfl

lemma incl_cup (h : i+j=n) (x : H.g X i) (y : H.g X j) :
    H.incl X n (H.cup X h x y) = H.incl X i x * H.incl X j y := by
  subst n
  change _ = H.mulLin X _ _
  rw [mulLin, totalLift_incl, LinearMap.flip_apply, totalLift_incl]
  rfl

instance : Ring (H.Total X) where
  one_mul x := by
    induction x using Total.induction with
    | zero => rw [mul_zero]
    | add _ _ h g => rw [mul_add, h, g]
    | incl i => rw [← H.incl_one X, ← H.incl_cup X (zero_add i), one_cup]
  mul_one x := by
    induction x using Total.induction with
    | zero => rw [zero_mul]
    | add _ _ h g => rw [add_mul, h, g]
    | incl i => rw [← H.incl_one X, ← H.incl_cup X (add_zero i), cup_one]
  mul_assoc x y z := by
    induction x using Total.induction with
    | zero => rw [zero_mul, zero_mul, zero_mul]
    | add _ _ h g => rw [add_mul, add_mul, add_mul, h, g]
    | incl i x =>
      induction y using Total.induction with
      | zero => rw [mul_zero, zero_mul, mul_zero]
      | add _ _ h g => rw [mul_add, add_mul, add_mul, mul_add, h, g]
      | incl j y =>
        induction z using Total.induction with
        | zero => rw [mul_zero, mul_zero, mul_zero]
        | add _ _ h g => rw [mul_add, mul_add, mul_add, h, g]
        | incl l z =>
          rw [← H.incl_cup X rfl, ← H.incl_cup X rfl, H.assoc X _ rfl,
              incl_cup, incl_cup]

instance : Algebra R (H.Total X) :=
  Algebra.ofModule
    (fun r x y => LinearMap.congr_fun (map_smul (H.mulLin X) r x) y)
    (fun r x y => map_smul (H.mulLin X x) r y)

lemma incl_pow (x : H.g X i) (n : ℕ) (h : n*i=j) :
    H.incl X j (H.pow X x n h) = H.incl X i x ^ n := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := by rw [← h]; simp
    simp
  | succ n ih => rw [pow_succ _ _ _ _ _ rfl, incl_cup, ih, _root_.pow_succ']

lemma incl_commute (hi : Even i) (x : H.g X i) (y : H.Total X) :
    Commute (H.incl X i x) y := by
  induction y using Total.induction with
  | zero => exact Commute.zero_right _
  | add _ _ h g => exact h.add_right g
  | incl j y =>
    show _ * _ = _ * _
    rw [← H.incl_cup X rfl, H.comm_even X hi, incl_cup]

lemma proj_incl_mul (h : i+j=n) (x : H.g X i) (y : H.Total X) :
    H.proj X n (H.incl X i x * y) = H.cup X h x (H.proj X j y) := by
  induction y using Total.induction with
  | zero => simp
  | add _ _ h g => rw [mul_add, map_add, h, g, map_add, map_add]
  | incl l y =>
    obtain rfl | hn := eq_or_ne l j
    · rw [← H.incl_cup X h, proj_incl, proj_incl]
    · rw [← H.incl_cup X rfl, proj_incl_ne _ _ (by omega), proj_incl_ne _ _ hn, map_zero]

lemma proj_mul_incl (h : i+j=n) (x : H.Total X) (y : H.g X j) :
    H.proj X n (x * H.incl X j y) = H.cup X h (H.proj X i x) y := by
  induction x using Total.induction with
  | zero => simp
  | add _ _ h g =>
    rw [add_mul, map_add, h, g, map_add, map_add, LinearMap.add_apply]
  | incl l x =>
    obtain rfl | hn := eq_or_ne l i
    · rw [← H.incl_cup X h, proj_incl, proj_incl]
    · rw [← H.incl_cup X rfl, proj_incl_ne _ _ (by omega), proj_incl_ne _ _ hn,
          map_zero, LinearMap.zero_apply]

/-! ## Restrictions on degrees -/

def supportedIn (p : ℤ → Prop) (x : H.Total X) : Prop :=
  ∀ i, ¬p i → H.proj X i x = 0

def supported (p : ℤ → Prop) : Submodule R (H.Total X) where
  carrier := {x | H.supportedIn X p x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy i hi := by rw [map_add, hx i hi, hy i hi, add_zero]
  smul_mem' _ _ hx i hi := by rw [map_smul, hx i hi, smul_zero]

lemma supportedIn_incl {p : ℤ → Prop} (hi : p i) (x : H.g X i) :
    H.supportedIn X p (H.incl X i x) := by
  intro j hj
  exact H.proj_incl_ne X (by rintro rfl; contradiction) _

variable {H X} in
lemma supportedIn.induct {p : ℤ → Prop} {motive : H.Total X → Prop}
    {x : H.Total X} (hx : H.supportedIn X p x)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (incl : ∀ i, p i → ∀ x, motive (H.incl X i x)) :
    motive x := by
  classical
  let s := DFinsupp.support x
  have e : ∑ i ∈ s, H.incl X i (H.proj X i x) = x :=
    DirectSum.sum_support_of _
  rw [← e]
  refine Finset.sum_induction _ _ add zero fun i _ => ?_
  by_cases hi : p i
  · exact incl i hi _
  · rw [hx i hi, map_zero]
    exact zero

section

variable {H X} {p q : ℤ → Prop} {x y : H.Total X}

lemma supportedIn.add (hx : H.supportedIn X p x) (hy : H.supportedIn X p y) :
    H.supportedIn X p (x+y) :=
  (H.supported X p).add_mem hx hy

lemma supportedIn.mul (hx : H.supportedIn X p x) (hy : H.supportedIn X q y)
    {s : ℤ → Prop} (h : ∀ i j, p i → q j → s (i+j)) :
    H.supportedIn X s (x*y) := by
  refine hx.induct (motive := fun x => H.supportedIn X s (x*y)) ?_ (fun x y ih jh => ?_) fun i hi a => ?_
  · rw [zero_mul]
    exact (H.supported X s).zero_mem
  · rw [add_mul]
    exact ih.add jh
  · intro n hn
    rw [H.proj_incl_mul X (show i + (n-i) = n by omega), hy, map_zero]
    intro hj
    exact hn (by simpa using h _ _ hi hj)

end

/-! ## Even algebra -/

def evenAlgebra : Subalgebra R (H.Total X) where
  __ := H.supported X Even
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← H.incl_one X, ← map_smul]
    exact H.supportedIn_incl X Even.zero _
  mul_mem' hx hy := supportedIn.mul hx hy fun _ _ hi hj => hi.add hj

def Ev : Type u := H.evenAlgebra X

lemma commute_even (x y : H.Total X) (hx : x ∈ H.evenAlgebra X) :
    Commute x y :=
  supportedIn.induct hx (motive := fun x => Commute x y)
    (Commute.zero_left y)
    (fun _ _ ih jh => ih.add_left jh)
    fun _ hi a => H.incl_commute X hi a y

instance : CommRing (H.Ev X) where
  toRing := inferInstanceAs (Ring (H.evenAlgebra X))
  mul_comm x _ := Subtype.ext (H.commute_even X _ _ x.2)

instance : Algebra R (H.Ev X) :=
  inferInstanceAs (Algebra R (H.evenAlgebra X))

def ofEv : H.Ev X →ₐ[R] H.Total X :=
  (H.evenAlgebra X).val

lemma ofEv_injective : Injective (H.ofEv X) := Subtype.val_injective

def inclEv (i : ℤ) : H.g X (2*i) →ₗ[R] H.Ev X :=
  (H.incl X _).codRestrict (H.evenAlgebra X).toSubmodule fun x =>
    H.supportedIn_incl X (even_two_mul i) x

def projEv (i : ℤ) : H.Ev X →ₗ[R] H.g X (2*i) :=
  H.proj X _ ∘ₗ (H.ofEv X).toLinearMap

@[simp] lemma ofEv_inclEv (x : H.g X (2*i)) :
    H.ofEv X (H.inclEv X i x) = H.incl X (2*i) x := rfl

lemma ofEv_mem (x : H.Ev X) : H.ofEv X x ∈ H.evenAlgebra X := x.2

lemma ofEv_supported (x : H.Ev X) : H.supportedIn X Even (H.ofEv X x) := x.2

lemma proj_ofEv (x : H.Ev X) :
    H.proj X (2*i) (H.ofEv X x) = H.projEv X i x := rfl

@[simp] lemma projEv_inclEv (x : H.g X (2*i)) :
    H.projEv X i (H.inclEv X i x) = x :=
  H.proj_incl X x

@[simp] lemma projEv_inclEv_ne (h : i ≠ j) (x : H.g X (2*i)) :
    H.projEv X j (H.inclEv X i x) = 0 :=
  H.proj_incl_ne X (by omega) x

lemma inclEv_injective (i : ℤ) : Injective (H.inclEv X i) :=
  LeftInverse.injective (H.projEv_inclEv X)

variable {H X} in
@[ext] lemma Ev.ext {x y : H.Ev X} (h : ∀ i, H.projEv X i x = H.projEv X i y) :
    x = y := by
  apply H.ofEv_injective
  ext i
  by_cases hi : Even i
  · obtain ⟨j,rfl⟩ := hi
    rw [← two_mul]
    exact h _
  · rw [H.ofEv_supported X x i hi, H.ofEv_supported X y i hi]

variable {H X} in
@[elab_as_elim] lemma Ev.induction {motive : H.Ev X → Prop} (x : H.Ev X)
    (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (incl : ∀ i x, motive (H.inclEv X i x)) :
    motive x := by
  let P (z : H.Total X) := ∃ y, H.ofEv X y = z ∧ motive y
  suffices P (H.ofEv X x) by
    obtain ⟨y,h,hy⟩ := this
    rwa [← H.ofEv_injective X h]
  refine (H.ofEv_supported X x).induct (motive := P) ⟨0,map_zero _,zero⟩ ?_ ?_
  · rintro _ _ ⟨y,rfl,hy⟩ ⟨z,rfl,hz⟩
    exact ⟨_,map_add _ y z,add y z hy hz⟩
  · rintro i ⟨j,h⟩
    obtain rfl : i = 2*j := by omega
    exact fun z => ⟨_,H.ofEv_inclEv X z,incl j z⟩

@[simp] lemma inclEv_one : H.inclEv X 0 (H.one X) = 1 := rfl

lemma inclEv_cup (h : 2*i+2*j=2*n) (x : H.g X (2*i)) (y : H.g X (2*j)) :
    H.inclEv X n (H.cup X h x y) = H.inclEv X i x * H.inclEv X j y :=
  H.ofEv_injective X (H.incl_cup X h x y)

lemma inclEv_pow (x : H.g X (2*i)) (n : ℕ) (h : n*(2*i)=2*j) :
    H.inclEv X j (H.pow X x n h) = H.inclEv X i x ^ n := by
  apply H.ofEv_injective
  rw [ofEv_inclEv, incl_pow, map_pow, ofEv_inclEv]

lemma projEv_inclEv_mul (h : 2*i+2*j=2*n) (x : H.g X (2*i)) (y : H.Ev X) :
    H.projEv X n (H.inclEv X i x * y) = H.cup X h x (H.projEv X j y) :=
  H.proj_incl_mul X h x (H.ofEv X y)

lemma projEv_mul_inclEv (h : 2*i+2*j=2*n) (x : H.Ev X) (y : H.g X (2*j)) :
    H.projEv X n (x * H.inclEv X j y) = H.cup X h (H.projEv X i x) y :=
  H.proj_mul_incl X h (H.ofEv X x) y

/-! ## Maps of graded algebras

We allow maps without specified semilinearity, e.g. between cohomologies
whose coefficients needn't match.
-/

variable {X}

section

variable {H}
variable {k' R' : Type} [CommRing k'] [CommRing R']
variable {H' : Coh k' R'} {X' : SchFT k'}
variable (f : ∀ i, H.g X i →+ H'.g X' i)

structure Maps : Prop where
  one : f 0 (H.one X) = H'.one X'
  cup {i j n : ℤ} (h : i+j=n) (x : H.g X i) (y : H.g X j) :
    f n (H.cup X h x y) = H'.cup X' h (f i x) (f j y)

def mapTotal : H.Total X →+ H'.Total X' := DirectSum.map f

@[simp] lemma mapTotal_incl (x : H.g X i) :
    mapTotal f (H.incl X i x) = H'.incl X' i (f i x) :=
  DirectSum.map_of ..

@[simp] lemma proj_mapTotal (i : ℤ) (x : H.Total X) :
    H'.proj X' i (mapTotal f x) = f i (H.proj X i x) :=
  DirectSum.map_apply ..

lemma supportedIn.map {p : ℤ → Prop} {x : H.Total X} (hx : H.supportedIn X p x) :
    H'.supportedIn X' p (mapTotal f x) := by
  intro i hi
  rw [proj_mapTotal, hx i hi, map_zero]

def mapEv : H.Ev X →+ H'.Ev X' where
  toFun x := ⟨mapTotal f (H.ofEv X x), (H.ofEv_supported X x).map f⟩
  map_zero' := H'.ofEv_injective X' (map_zero (mapTotal f))
  map_add' _ _ := H'.ofEv_injective X' (map_add (mapTotal f) _ _)

@[simp] lemma ofEv_mapEv (x : H.Ev X) :
    H'.ofEv X' (mapEv f x) = mapTotal f (H.ofEv X x) := rfl

@[simp] lemma mapEv_inclEv (i : ℤ) (x : H.g X (2*i)) :
    mapEv f (H.inclEv X i x) = H'.inclEv X' i (f _ x) :=
  H'.ofEv_injective X' (mapTotal_incl f x)

@[simp] lemma projEv_mapEv (i : ℤ) (x : H.Ev X) :
    H'.projEv X' i (mapEv f x) = f _ (H.projEv X i x) :=
  proj_mapTotal f _ _

namespace Maps

variable {f} (hf : Maps f)
include hf

lemma mapTotal_one : mapTotal f 1 = 1 := by
  rw [← H.incl_one X, mapTotal_incl, hf.one, incl_one]

lemma mapTotal_mul (x y : H.Total X) : mapTotal f (x*y) = mapTotal f x * mapTotal f y := by
  induction x using Total.induction with
  | zero => simp
  | add _ _ ih jh => rw [add_mul, map_add, map_add, add_mul, ih, jh]
  | incl i x =>
    induction y using Total.induction with
    | zero => simp
    | add _ _ ih jh => rw [mul_add, map_add, map_add, mul_add, ih, jh]
    | incl j y => rw [← H.incl_cup X rfl, mapTotal_incl, hf.cup, incl_cup,
                     mapTotal_incl, mapTotal_incl]

def mapTotalHom : H.Total X →+* H'.Total X' where
  __ := mapTotal f
  map_one' := hf.mapTotal_one
  map_mul' := hf.mapTotal_mul

@[simp] lemma mapTotalHom_apply (x : H.Total X) :
    hf.mapTotalHom x = mapTotal f x := rfl

lemma mapEv_one : mapEv f 1 = 1 :=
  H'.ofEv_injective X' hf.mapTotal_one

lemma mapEv_mul (x y : H.Ev X) : mapEv f (x*y) = mapEv f x * mapEv f y :=
  H'.ofEv_injective X' (hf.mapTotal_mul (H.ofEv X x) (H.ofEv X y))

def mapEvHom : H.Ev X →+* H'.Ev X' where
  __ := mapEv f
  map_one' := hf.mapEv_one
  map_mul' := hf.mapEv_mul

@[simp] lemma mapEvHom_apply (x : H.Ev X) :
    hf.mapEvHom x = mapEv f x := rfl

lemma pow (x : H.g X i) (m : ℕ) (h : m*i=j) :
    f j (H.pow X x m h) = H'.pow X' (f i x) m h := by
  apply H'.incl_injective X'
  rw [← mapTotal_incl, incl_pow, incl_pow, ← mapTotal_incl]
  exact map_pow hf.mapTotalHom _ _

end Maps

end

/-! ## Pullbacks -/

variable {Y Z : SchFT k}

def pullTotal (f : X ⟶ Y) : H.Total Y →ₗ[R] H.Total X where
  __ := mapTotal fun i => (H.pull f i).toAddMonoidHom
  map_smul' r x := by ext i; simp

def pullEv (f : X ⟶ Y) : H.Ev Y →ₗ[R] H.Ev X where
  __ := mapEv fun i => (H.pull f i).toAddMonoidHom
  map_smul' r x := by ext i; simp

@[simp] lemma pullTotal_incl (f : X ⟶ Y) (x : H.g Y i) :
    H.pullTotal f (H.incl Y i x) = H.incl X i (H.pull f i x) :=
  mapTotal_incl (fun i => (H.pull f i).toAddMonoidHom) x

@[simp] lemma proj_pullTotal (f : X ⟶ Y) (i : ℤ) (x : H.Total Y) :
    H.proj X i (H.pullTotal f x) = H.pull f i (H.proj Y i x) :=
  proj_mapTotal (fun i => (H.pull f i).toAddMonoidHom) i x

@[simp] lemma ofEv_pullEv (f : X ⟶ Y) (x : H.Ev Y) :
    H.ofEv X (H.pullEv f x) = H.pullTotal f (H.ofEv Y x) := rfl

@[simp] lemma pullEv_inclEv (f : X ⟶ Y) (i : ℤ) (x : H.g Y (2*i)) :
    H.pullEv f (H.inclEv Y i x) = H.inclEv X i (H.pull f _ x) :=
  H.ofEv_injective X (H.pullTotal_incl f x)

@[simp] lemma projEv_pullEv (f : X ⟶ Y) (i : ℤ) (x : H.Ev Y) :
    H.projEv X i (H.pullEv f x) = H.pull f _ (H.projEv Y i x) :=
  H.proj_pullTotal f _ _

namespace Law

variable {H} {good : SchFT k → Prop} (hl : H.Law good)
include hl

lemma pull_maps (hx : good X) (hy : good Y) (f : X ⟶ Y) :
    Maps (fun i => (H.pull f i).toAddMonoidHom) where
  one := hl.pull_one hx hy f
  cup := hl.pull_cup hx hy f

lemma pullTotal_id (hx : good X) :
    H.pullTotal (𝟙 X) = LinearMap.id := by
  ext x i
  simp [hl.pull_id hx]

lemma pullTotal_comp (hx : good X) (hy : good Y) (hz : good Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    H.pullTotal (f ≫ g) = H.pullTotal f ∘ₗ H.pullTotal g := by
  ext x i
  simp [hl.pull_comp hx hy hz]

lemma pullTotal_one (hx : good X) (hy : good Y) (f : X ⟶ Y) :
    H.pullTotal f 1 = 1 :=
  (hl.pull_maps hx hy f).mapTotal_one

lemma pullTotal_mul (hx : good X) (hy : good Y) (f : X ⟶ Y) (x y : H.Total Y) :
    H.pullTotal f (x*y) = H.pullTotal f x * H.pullTotal f y :=
  (hl.pull_maps hx hy f).mapTotal_mul x y

def pullTotalHom (hx : good X) (hy : good Y) (f : X ⟶ Y) : H.Total Y →ₐ[R] H.Total X :=
  AlgHom.ofLinearMap (H.pullTotal f) (hl.pullTotal_one hx hy f) (hl.pullTotal_mul hx hy f)

@[simp] lemma pullTotalHom_apply (hx : good X) (hy : good Y) (f : X ⟶ Y) (x : H.Total Y) :
    hl.pullTotalHom hx hy f x = H.pullTotal f x := rfl

lemma pullEv_id (hx : good X) :
    H.pullEv (𝟙 X) = LinearMap.id := by
  ext x i
  simp [hl.pull_id hx]

lemma pullEv_comp (hx : good X) (hy : good Y) (hz : good Z) (f : X ⟶ Y) (g : Y ⟶ Z) :
    H.pullEv (f ≫ g) = H.pullEv f ∘ₗ H.pullEv g := by
  ext x i
  simp [hl.pull_comp hx hy hz]

lemma pullEv_one (hx : good X) (hy : good Y) (f : X ⟶ Y) :
    H.pullEv f 1 = 1 :=
  (hl.pull_maps hx hy f).mapEv_one

lemma pullEv_mul (hx : good X) (hy : good Y) (f : X ⟶ Y) (x y : H.Ev Y) :
    H.pullEv f (x*y) = H.pullEv f x * H.pullEv f y :=
  (hl.pull_maps hx hy f).mapEv_mul x y

def pullEvHom (hx : good X) (hy : good Y) (f : X ⟶ Y) : H.Ev Y →ₐ[R] H.Ev X :=
  AlgHom.ofLinearMap (H.pullEv f) (hl.pullEv_one hx hy f) (hl.pullEv_mul hx hy f)

@[simp] lemma pullEvHom_apply (hx : good X) (hy : good Y) (f : X ⟶ Y) (x : H.Ev Y) :
    hl.pullEvHom hx hy f x = H.pullEv f x := rfl

end Law

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
