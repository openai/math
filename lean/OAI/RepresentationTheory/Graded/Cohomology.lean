import OAI.CategoryTheory.BigradedDG.Morita.Cohomology
import OAI.CategoryTheory.BigradedDG.Tensor
import OAI.RepresentationTheory.Graded.TorusGrading

/-!
Subcomplexes, homogeneous pairings and their descent to bigraded cohomology.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {i j : Degree} {L : Grading ℂ U} {M : Grading ℂ V} {N : Grading ℂ W}
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

/-- Linear map respects complexes. -/
structure ChainCompatible (C : Complex ℂ U) (D : Complex ℂ V) (f : U →ₗ[ℂ] V) : Prop where
  grade : PreservesDegree C.toGrading D.toGrading f
  d (x : U) : f (C.d x) = D.d (f x)

def ChainCompatible.map {f : U →ₗ[ℂ] V} (h : ChainCompatible C D f) : CochainMap C D :=
  ⟨f, h.grade, h.d⟩

theorem chainCompatible_map (f : CochainMap C D) : ChainCompatible C D f.map :=
  ⟨f.preservesDegree, f.comm⟩

theorem ChainCompatible.id (C : Complex ℂ U) : ChainCompatible C C LinearMap.id :=
  ⟨fun _ _ h => h, fun _ => rfl⟩

theorem ChainCompatible.comp {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} (hg : ChainCompatible D E g)
    (hf : ChainCompatible C D f) :
    ChainCompatible C E (g ∘ₗ f) :=
  ⟨hg.grade.comp hf.grade, by simp [hg.d, hf.d]⟩

theorem ChainCompatible.cancel_left {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} (hg : ChainCompatible D E g)
    (inj : Function.Injective g) (h : ChainCompatible C E (g ∘ₗ f)) : ChainCompatible C D f :=
  ⟨fun _ _ hx => hg.grade.reflect inj (h.grade hx), fun x =>
    inj (by rw [hg.d]; exact h.d x)⟩

theorem ChainCompatible.cancel_right {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W} (hf : ChainCompatible C D f)
    (surj : Function.Surjective f) (h : ChainCompatible C E (g ∘ₗ f)) : ChainCompatible D E g :=
  ⟨fun _ _ hy => by
      obtain ⟨x, hx, rfl⟩ := hf.grade.lift (surj _) hy
      exact h.grade hx,
   fun y => by obtain ⟨x,rfl⟩ := surj y; rw [← hf.d]; exact h.d x⟩

theorem ChainCompatible.symm {f : U ≃ₗ[ℂ] V} (hf : ChainCompatible C D f.toLinearMap) :
    ChainCompatible D C f.symm.toLinearMap :=
  hf.cancel_right f.surjective (by simpa using ChainCompatible.id C)

/-- Graded subspace. -/
def GradedSubspace (L : Grading ℂ U) (S : Submodule ℂ U) : Prop :=
  (scale L).Stable S

variable {S : Submodule ℂ U}

theorem PreservesDegree.range {f : U →ₗ[ℂ] V} (hf : PreservesDegree L M f) :
    GradedSubspace M f.range := (graded_iff.mp hf).range

theorem PreservesDegree.ker {f : U →ₗ[ℂ] V} (hf : PreservesDegree L M f) :
    GradedSubspace L f.ker := (graded_iff.mp hf).ker

namespace GradedSubspace

variable (h : GradedSubspace L S)

def sub : GradedSubspace L S → Grading ℂ S := fun h =>
  install ((scale L).sub S h)

theorem into : PreservesDegree h.sub L S.subtype :=
  graded_iff.mpr (by rw [sub, scale_install]; exact (scale L).maps_sub S h)

theorem mem_sub {x : S} : x ∈ h.sub.component i ↔ x.val ∈ L.component i :=
  ⟨fun hx => h.into hx, h.into.reflect S.subtype_injective⟩

include h in
theorem proj {x : U} (i : Degree) (hx : x ∈ S) :
    L.proj i x ∈ S :=
  h.into.proj i ⟨x, hx⟩ ▸ (h.sub.proj i ⟨x, hx⟩).property

def quot : GradedSubspace L S → Grading ℂ (U ⧸ S) := fun h =>
  install ((scale L).quot S h)

theorem out : PreservesDegree L h.quot S.mkQ :=
  graded_iff.mpr (by rw [quot, scale_install]; exact (scale L).maps_quot S h)

end GradedSubspace

structure Subcomplex (C : Complex ℂ U) (S : Submodule ℂ U) : Prop where
  grade : GradedSubspace C.toGrading S
  d : ∀ ⦃x⦄, x ∈ S → C.d x ∈ S

namespace Subcomplex

def sub (h : Subcomplex C S) : Complex ℂ S where
  toGrading := h.grade.sub
  d := C.d.restrict (fun _ hx => h.d hx)
  d_mem _ _ hx := h.grade.mem_sub.mpr (C.d_mem (h.grade.mem_sub.mp hx))
  d_sq x := Subtype.ext (C.d_sq x.val)

theorem into (h : Subcomplex C S) : ChainCompatible h.sub C S.subtype :=
  ⟨h.grade.into, fun _ => rfl⟩

def quot (h : Subcomplex C S) : Complex ℂ (U ⧸ S) where
  toGrading := h.grade.quot
  d := S.mapQ S C.d h.d
  d_mem i x hx := by
    obtain ⟨x, hx', rfl⟩ := h.grade.out.lift (S.mkQ_surjective x) hx
    exact h.grade.out (C.d_mem hx')
  d_sq x := by
    obtain ⟨x, rfl⟩ := S.mkQ_surjective x
    change S.mkQ (C.d (C.d x)) = 0
    rw [C.d_sq, map_zero]

theorem out (h : Subcomplex C S) : ChainCompatible C h.quot S.mkQ :=
  ⟨h.grade.out, fun _ => rfl⟩

end Subcomplex

theorem ChainCompatible.range {f : U →ₗ[ℂ] V} (hf : ChainCompatible C D f) : Subcomplex D f.range :=
  ⟨hf.grade.range, by rintro _ ⟨x, rfl⟩; exact ⟨_, hf.d x⟩⟩

theorem ChainCompatible.ker {f : U →ₗ[ℂ] V} (hf : ChainCompatible C D f) : Subcomplex C f.ker :=
  ⟨hf.grade.ker, by
    intro x (hx : f x = 0)
    rw [LinearMap.mem_ker, hf.d, hx, map_zero]⟩

/-- Degrees satisfying p. -/
def region (L : Grading ℂ U) (p : Degree → Prop) : Submodule ℂ U where
  carrier := {x | ∀ i, ¬ p i → L.proj i x = 0}
  zero_mem' := by simp
  add_mem' h h' i hi := by rw [map_add, h i hi, h' i hi, add_zero]
  smul_mem' r _ h i hi := by rw [map_smul, h i hi, smul_zero]

variable {p q : Degree → Prop}

theorem mem_region {x : U} :
    x ∈ region L p ↔ ∀ i, L.proj i x ≠ 0 → p i :=
  forall_congr' fun _ => not_imp_comm

theorem region_gr (L : Grading ℂ U) (p : Degree → Prop) :
    GradedSubspace L (region L p) := by
  intro z x hx i hi
  rw [proj_scale, hx i hi, smul_zero]

theorem region_on {x : U} (hx : x ∈ L.component i) (hp : p i) : x ∈ region L p :=
  fun _ hj => L.proj_eq_zero_of_ne (fun e => hj (e.symm ▸ hp)) hx

theorem region_witness {x : U} (hx : x ∈ L.component i) (hne : x ≠ 0)
    (hr : x ∈ region L p) : p i :=
  mem_region.mp hr i (by rwa [L.mem_component.mp hx])

@[elab_as_elim]
theorem on_region {x : U} (hr : x ∈ region L p)
    {P : U → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (term : ∀ i, p i → ∀ x, x ∈ L.component i → P x) : P x := by
  let h := region_gr L p
  refine h.sub.induction (p := fun x => P x.val) ⟨x, hr⟩ ?_
    (fun _ _ ih ih' => add _ _ ih ih')
  intro i y hy
  by_cases e : y.val = 0
  · rw [e]; exact zero
  exact term i (region_witness (h.into hy) e y.property) _ (h.into hy)

theorem region_map {f : U →ₗ[ℂ] V} (h : PreservesDegree L M f) {x : U}
    (hx : x ∈ region L p) : f x ∈ region M p := by
  intro i hi
  rw [← h.proj, hx i hi, map_zero]

theorem region_stable (C : Complex ℂ U) (h : ∀ i, p i → p (i+step)) :
    Subcomplex C (region C.toGrading p) := by
  refine ⟨region_gr _ _, fun x hx => ?_⟩
  refine on_region hx (by simp) ?_ ?_
  · intro _ _ ih ih'
    rw [map_add]; exact Submodule.add_mem _ ih ih'
  · exact fun i hi _ hy => region_on (C.d_mem hy) (h i hi)

/-- Grading supported in p. -/
def SupportedIn (L : Grading ℂ U) (p : Degree → Prop) : Prop :=
  ∀ ⦃i x⦄, x ∈ L.component i → x ≠ 0 → p i

namespace SupportedIn

theorem mem (h : SupportedIn L p) (x : U) : x ∈ region L p :=
  mem_region.mpr fun i => h (L.mem_component.mpr (L.proj_idempotent i x))

theorem of_mem (h : ∀ x, x ∈ region L p) : SupportedIn L p :=
  fun _ x hx hne => region_witness hx hne (h x)

theorem mono (h : SupportedIn L p) (hp : ∀ i, p i → q i) : SupportedIn L q :=
  fun _ _ hx hne => hp _ (h hx hne)

theorem image {f : U →ₗ[ℂ] V} (h : SupportedIn L p)
    (hf : PreservesDegree L M f) (surj : Function.Surjective f) : SupportedIn M p :=
  of_mem (fun y => by obtain ⟨x, rfl⟩ := surj y; exact region_map hf (h.mem x))

theorem preimage {f : U →ₗ[ℂ] V} (h : SupportedIn M p)
    (hf : PreservesDegree L M f) (inj : Function.Injective f) : SupportedIn L p :=
  fun _ _ hx hne => h (hf hx) (fun e => hne (inj (e.trans (map_zero _).symm)))

@[elab_as_elim]
theorem induction (h : SupportedIn L p) (x : U) {P : U → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (term : ∀ i, p i → ∀ x, x ∈ L.component i → P x) : P x :=
  on_region (h.mem x) zero add term

end SupportedIn

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG
variable {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {i j : Degree} {L : Grading ℂ U} {M : Grading ℂ V} {N : Grading ℂ W}
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

/-- Torus sign to pass degree i. -/
def signElement (i : Degree) : GradingTorus := minus ^ i.1

@[simp] theorem signElement_zero : signElement 0 = 1 := by simp [signElement]

@[simp] theorem signElement_step : signElement step = minus := by simp [signElement]

theorem signElement_add (i j : Degree) : signElement (i+j) = signElement i * signElement j := by
  simp [signElement, zpow_add]

@[simp] theorem signElement_sq (i : Degree) : signElement i * signElement i = 1 := by
  rw [signElement, ← mul_zpow, show minus * minus = 1 by ext <;> simp [minus], one_zpow]

@[simp] theorem signElement_val (i : Degree) : (signElement i).1.val = sign ℂ i := by
  simp [signElement, minus, sign]

theorem character_signElement (i j : Degree) : character (signElement i) j = koszulSign i j := by
  have h : (signElement i).2.val = sign ℂ i := by simp [signElement, minus, sign]
  rw [character, totalDegree, zpow_add₀ (signElement i).1.ne_zero, signElement_val, h,
    mul_assoc, ← mul_zpow, sign_sq, one_zpow, mul_one, sign, ← zpow_mul]
  rfl

theorem scale_signElement {x : U} (hx : x ∈ L.component i) (j : Degree) :
    scale L (signElement j) x = koszulSign j i • x := by
  rw [scale_on hx, character_signElement]

def tensorL (L : Grading ℂ U) (M : Grading ℂ V) : Grading ℂ (U ⊗[ℂ] V) :=
  (tensor (Cochain.zeroDifferential L) (Cochain.zeroDifferential M)).cx.toGrading

theorem degree_tmul {x : U} {y : V} (hx : x ∈ L.component i) (hy : y ∈ M.component j) :
    x ⊗ₜ[ℂ] y ∈ (tensorL L M).component (i+j) :=
  Tensor.tmul_mem (Cochain.zeroDifferential L) (Cochain.zeroDifferential M) hx hy

theorem scale_tmul (L : Grading ℂ U) (M : Grading ℂ V) (z : GradingTorus) (x : U) (y : V) :
    scale (tensorL L M) z (x ⊗ₜ[ℂ] y) = scale L z x ⊗ₜ[ℂ] scale M z y :=
  (graded₂_iff (b := TensorProduct.mk ℂ U V)).mp (fun _ _ _ _ => degree_tmul) z x y

@[elab_as_elim] theorem on_tmul {t : U ⊗[ℂ] V} (ht : t ∈ (tensorL L M).component i)
    {P : U ⊗[ℂ] V → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (tmul : ∀ j k, i = j+k → ∀ x ∈ L.component j, ∀ y ∈ M.component k, P (x ⊗ₜ[ℂ] y)) :
    P t :=
  Tensor.on_degree (Cochain.zeroDifferential L) (Cochain.zeroDifferential M) P zero tmul add ht

theorem SupportedIn.tensor {p q r : Degree → Prop}
    (h : SupportedIn L p) (h' : SupportedIn M q) (hr : ∀ i j, p i → q j → r (i+j)) :
    SupportedIn (tensorL L M) r := by
  intro i t ht
  contrapose!
  intro hn
  refine on_tmul ht rfl (by simp) ?_
  rintro j k rfl x hx y hy
  by_cases e : x = 0
  · simp [e]
  by_cases e' : y = 0
  · simp [e']
  exact (hn (hr j k (h hx e) (h' hy e'))).elim

def tensorCx (C : Complex ℂ U) (D : Complex ℂ V) : Complex ℂ (U ⊗[ℂ] V) :=
  Tensor.cx (Cochain.bundle C) (Cochain.bundle D)

theorem tensorCx_levels (C : Complex ℂ U) (D : Complex ℂ V) :
    (tensorCx C D).toGrading = tensorL C.toGrading D.toGrading := rfl

theorem parity_eq (X : Cochain) (x : X) : X.parity x = flipSign X.cx.toGrading x := by
  induction x using X.cx.toGrading.induction with
  | A => simp [*]
  | H i x hx => rw [X.parity_G hx, flipSign_on hx]

theorem tensor_d (C : Complex ℂ U) (D : Complex ℂ V) (x : U) (y : V) :
    (tensorCx C D).d (x ⊗ₜ[ℂ] y) =
      C.d x ⊗ₜ[ℂ] y + flipSign C.toGrading x ⊗ₜ[ℂ] D.d y :=
  congrArg (fun z : U => C.d x ⊗ₜ[ℂ] y + z ⊗ₜ[ℂ] D.d y) (parity_eq (Cochain.bundle C) x)

/-- Chain pairing. -/
structure IsChainPairing (C : Complex ℂ U) (D : Complex ℂ V) (E : Complex ℂ W)
    (b : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop where
  grade : Graded₂ C.toGrading D.toGrading E.toGrading b
  d (x : U) (y : V) :
    E.d (b x y) = b (C.d x) y + b (flipSign C.toGrading x) (D.d y)

theorem pair_tmul (C : Complex ℂ U) (D : Complex ℂ V) :
    IsChainPairing C D (tensorCx C D) (TensorProduct.mk ℂ U V) :=
  ⟨fun _ _ _ _ => degree_tmul, tensor_d C D⟩

variable {b : U →ₗ[ℂ] V →ₗ[ℂ] W}

def IsChainPairing.pair (h : IsChainPairing C D E b) :
    Pairing (Cochain.bundle C) (Cochain.bundle D) (Cochain.bundle E) where
  e := b
  deg := h.grade
  diff i x hx y := (h.d x y).trans (by
    erw [flipSign_on (U := U) (L := C.toGrading) (i := i) (x := x) hx, map_smul]
    rfl)

theorem pair_ok {X Y Z : Cochain} (p : Pairing X Y Z) :
    IsChainPairing X.cx Y.cx Z.cx p.e :=
  ⟨p.deg, fun x y => (p.deriv x y).trans (by rw [parity_eq])⟩

theorem IsChainPairing.lift (h : IsChainPairing C D E b) :
    ChainCompatible (tensorCx C D) E (TensorProduct.lift b) :=
  chainCompatible_map (Tensor.lift h.pair)

theorem pair_iff :
    IsChainPairing C D E b ↔ ChainCompatible (tensorCx C D) E (TensorProduct.lift b) := by
  refine ⟨IsChainPairing.lift, fun h => ⟨?_, ?_⟩⟩
  · intro i j x y hx hy
    exact h.grade (degree_tmul hx hy)
  · intro x y
    simpa only [tensor_d, map_add, TensorProduct.lift.tmul] using (h.d (x ⊗ₜ[ℂ] y)).symm

variable {X : Type} [AddCommGroup X] [Module ℂ X] {O : Grading ℂ X} {F : Complex ℂ X}

theorem PreservesDegree.tensor {f : U →ₗ[ℂ] W} {g : V →ₗ[ℂ] X} (hf : PreservesDegree L N f)
    (hg : PreservesDegree M O g) :
    PreservesDegree (tensorL L M) (tensorL N O) (TensorProduct.map f g) := by
  intro i t ht
  refine on_tmul ht (by simp) ?_ ?_
  · intro _ _ ih ih'
    rw [map_add]; exact Submodule.add_mem _ ih ih'
  · rintro _ _ rfl x hx y hy
    rw [TensorProduct.map_tmul]
    exact degree_tmul (hf hx) (hg hy)

theorem ChainCompatible.tensor {f : U →ₗ[ℂ] W} {g : V →ₗ[ℂ] X} (hf : ChainCompatible C E f)
    (hg : ChainCompatible D F g) :
    ChainCompatible (tensorCx C D) (tensorCx E F) (TensorProduct.map f g) where
  grade := hf.grade.tensor hg.grade
  d t := by
    induction t with
    | add => simp [*]
    | tmul =>
      rw [tensor_d, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, tensor_d, hf.d, hg.d, hf.grade.scale]

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG
variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

abbrev Cohomology (D : Complex ℂ V) : Type :=
  Morita.Cohomology (Cochain.bundle D)

abbrev cohomologyGrading (D : Complex ℂ V) : Grading ℂ (Cohomology D) :=
  (Cochain.bundle D).coh.cx.toGrading

abbrev cohomologyComplex (D : Complex ℂ V) : Complex ℂ (Cohomology D) :=
  (Cochain.bundle D).coh.cx

def classOf (D : Complex ℂ V) (v : V) (h : D.d v = 0) : Cohomology D :=
  (Cochain.bundle D).cl v h

theorem classOf_congr {x y : V} {hx : D.d x = 0} {hy : D.d y = 0} (e : x = y) :
    classOf D x hx = classOf D y hy := by cases e; rfl

theorem classOf_eq_zero {x : V} (hx : D.d x = 0) :
    classOf D x hx = 0 ↔ ∃ y, D.d y = x :=
  (Cochain.bundle D).cl_eq0 hx

theorem classOf_eq {x y : V} (hx : D.d x = 0) (hy : D.d y = 0) :
    classOf D x hx = classOf D y hy ↔ ∃ z, D.d z = x - y :=
  (Cochain.bundle D).cl_eq hx hy

@[simp] theorem classOf_zero (D : Complex ℂ V) :
    classOf D 0 (map_zero _) = 0 :=
  (Cochain.bundle D).cl_zero _

theorem classOf_add {x y : V} (hx : D.d x = 0) (hy : D.d y = 0) :
    classOf D (x+y) (by rw [map_add, hx, hy, add_zero]) = classOf D x hx + classOf D y hy :=
  (Cochain.bundle D).cl_add hx hy

theorem classOf_degree {x : V} (hx : D.d x = 0) {i : Degree} (h : x ∈ D.component i) :
    classOf D x hx ∈ (cohomologyGrading D).component i :=
  (Cochain.bundle D).cl_G hx h

theorem rep (y : Cohomology D) : ∃ (x : V) (hx : D.d x = 0), classOf D x hx = y :=
  (Cochain.bundle D).surj y

theorem rep_degree {i : Degree} {y : Cohomology D} (h : y ∈ (cohomologyGrading D).component i) :
    ∃ x ∈ D.component i, ∃ hx : D.d x = 0, classOf D x hx = y :=
  (Cochain.bundle D).surj_G h

abbrev cycleQuotient (D : Complex ℂ V) : D.d.ker →ₗ[ℂ] Cohomology D :=
  (Cochain.bundle D).onto

theorem cycleQuotient_eq (D : Complex ℂ V) (x : D.d.ker) :
    cycleQuotient D x = classOf D x.val x.property := rfl

theorem cycleQuotient_surj (D : Complex ℂ V) : Function.Surjective (cycleQuotient D) := by
  intro y; obtain ⟨x, h, rfl⟩ := rep y; exact ⟨⟨x, h⟩, rfl⟩

def extendClass (D : Complex ℂ V) : V →ₗ[ℂ] Cohomology D :=
  (cycleQuotient D).exists_extend.choose

theorem extendClass_eq {x : V} (hx : D.d x = 0) :
    extendClass D x = classOf D x hx :=
  LinearMap.congr_fun (cycleQuotient D).exists_extend.choose_spec ⟨x, hx⟩

namespace ChainCompatible
variable {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}

def co (h : ChainCompatible C D f) : Cohomology C →ₗ[ℂ] Cohomology D :=
  (@mapH (Cochain.bundle C) (Cochain.bundle D) h.map).map

theorem co_classOf (h : ChainCompatible C D f) {x : U} (hx : C.d x = 0) :
    h.co (classOf C x hx) = classOf D (f x) (by rw [← h.d, hx, map_zero]) :=
  rfl

theorem graded_co (h : ChainCompatible C D f) :
    PreservesDegree (cohomologyGrading C) (cohomologyGrading D) h.co :=
  (@mapH (Cochain.bundle C) (Cochain.bundle D) h.map).preservesDegree

theorem co_id (x : Cohomology C) : (ChainCompatible.id C).co x = x := by
  obtain ⟨x, h, rfl⟩ := rep x; rfl

theorem co_comp (k : ChainCompatible D E g) (h : ChainCompatible C D f) (x : Cohomology C) :
    (k.comp h).co x = k.co (h.co x) := by obtain ⟨x,h,rfl⟩ := rep x; rfl

theorem quasi_iff (h : ChainCompatible C D f) : h.map.QuasiIso ↔ Function.Bijective h.co :=
  @quasi_iff_total (Cochain.bundle C) (Cochain.bundle D) h.map

end ChainCompatible

namespace IsChainPairing

variable {b : U →ₗ[ℂ] V →ₗ[ℂ] W}

theorem cycle (h : IsChainPairing C D E b)
    {x : U} (hx : C.d x = 0) {y : V} (hy : D.d y = 0) :
    E.d (b x y) = 0 := by simp [h.d,hx,hy]

end IsChainPairing

private theorem descend_aux (f : U →ₗ[ℂ] V) (h : ∀ x, f (C.d x) = 0) :
    ∃ g : Cohomology C →ₗ[ℂ] V, ∀ x hx, g (classOf C x hx) = f x := by
  obtain ⟨s, hs⟩ := (cycleQuotient C).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (cycleQuotient_surj C))
  refine ⟨f ∘ₗ C.d.ker.subtype ∘ₗ s, fun x hx => ?_⟩
  let y := s (classOf C x hx)
  change f y.val = f x
  obtain ⟨z, hz⟩ := (classOf_eq (x := y.val) y.property hx).mp
    (LinearMap.congr_fun hs (classOf C x hx))
  rw [← sub_eq_zero, ← map_sub, ← hz, h]

def descendCohomology (f : U →ₗ[ℂ] V) (h : ∀ x, f (C.d x) = 0) : Cohomology C →ₗ[ℂ] V :=
  (descend_aux f h).choose

theorem descendCohomology_classOf (f : U →ₗ[ℂ] V) (h : ∀ x, f (C.d x) = 0)
    (x : U) (hx : C.d x = 0) :
    descendCohomology f h (classOf C x hx) = f x :=
  (descend_aux f h).choose_spec x hx

end

end OAI.RepresentationTheory.Graded
