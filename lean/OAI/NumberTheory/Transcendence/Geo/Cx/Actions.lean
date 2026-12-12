module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Basic
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.Equiv.Basic

/-!
# Scalar actions on Cx and natural transformations

* `X.Scalar R`, `Cx.ScalarF R P` give module structures on complexes,
  respectively diagrams of complexes. They supply the instance on
  terms and cohomology. When constructing instances take care about
  definitional compatibility with the canonical ℤ-module when R=ℤ.
  The canonical instance `X.scalarInt` can be activated locally;
  `moduleH` is defeq-compatible for this instance. Avoid *assuming*
  an abstract `[X.Scalar ℤ]` (would create a diamond).
* `f.Linear R`, `f.Semilinear σ` each unfold to ∀ i r x, ... .
  Use `rw [h]` or `simp [h.map_smul, h.H_smul]`. Use `f.HLinear h i`
  for the induced linear map.
* `NatX P Q` for mixed-universe natural transformations.

-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u v w

namespace OAI.NumberTheory.Transcendence.Cx

/-- Action of R on a complex. Equivalently an R-module complex. -/
class Scalar (X : Cx) (R : Type*) [Ring R] where
  [inst (i : ℤ) : Module R (X.E i)]
  d_smul {i j : ℤ} (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x

attribute [implicit_reducible] Scalar.inst
attribute [instance low] Scalar.inst

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}}
  {i j : ℤ} {R S T : Type*} [Ring R] [Ring S] [Ring T]

section
variable [X.Scalar R]

@[simp] lemma d_smul (h : i + 1 = j) (r : R) (x : X.E i) :
    X.d h (r • x) = r • X.d h x :=
  Scalar.d_smul ..

/-- Multiplication by a scalar. -/
@[implicit_reducible] def smulMap (X : Cx) [X.Scalar R] (r : R) : X ⟶ₖ X where
  f _ := {
    toFun := fun x => r • x
    map_zero' := smul_zero _
    map_add' := smul_add _ }
  comm _ _ := d_smul ..

@[simp] lemma smulMap_f_apply (r : R) (x : X.E i) : (X.smulMap r).f i x = r • x := rfl

instance (priority := low) moduleH : Module R (X.H i) where
  smul r := (X.smulMap r).H i
  smul_add r := map_add _
  smul_zero r := map_zero _
  one_smul x := by
    change (X.smulMap (1 : R)).H i x = x
    rw [show X.smulMap (1 : R) = Hom.id X by ext; simp]
    simp
  mul_smul r s x := by
    have h : X.smulMap (r * s) = (X.smulMap r).comp (X.smulMap s) := by
      ext; simp [mul_smul]
    change (X.smulMap (r * s)).H i x = _
    rw [h, Hom.comp_H]
    rfl
  add_smul r s x := by
    have h : X.smulMap (r + s) = X.smulMap r + X.smulMap s := by
      ext; simp [add_smul]
    change (X.smulMap (r + s)).H i x = _
    rw [h, Hom.add_H]
    rfl
  zero_smul x := by
    change (X.smulMap (0 : R)).H i x = _
    rw [show X.smulMap (0 : R) = 0 by ext; simp, Hom.zero_H]
    rfl

end

@[implicit_reducible]
def scalarInt (X : Cx) : X.Scalar ℤ where
  d_smul _ _ _ := map_zsmul ..

section
variable [X.Scalar R]

@[simp] lemma smulMap_H_apply (r : R) (x : X.H i) : (X.smulMap r).H i x = r • x := rfl

@[simp] lemma Cycle.smul (r : R) {x : X.E i} (hx : X.Cycle x) : X.Cycle (r • x) :=
  hx.map (X.smulMap r)

lemma Bdry.smul (r : R) {x : X.E i} (hx : X.Bdry x) : X.Bdry (r • x) :=
  hx.map (X.smulMap r)

@[simp] lemma cl_smul (r : R) {x : X.E i} (hx : X.Cycle x) : X.cl (r • x) = r • X.cl x :=
  ((X.smulMap r).H_cl hx).symm

instance moduleHComm [X.Scalar S] [SMulCommClass R S (X.E i)] :
    SMulCommClass R S (X.H i) where
  smul_comm r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_comm r s x]

instance moduleHTower [X.Scalar S] [SMul R S] [IsScalarTower R S (X.E i)] :
    IsScalarTower R S (X.H i) where
  smul_assoc r s a := by
    obtain ⟨x, hx, rfl⟩ := cl_surj a
    simp only [← cl_smul _ hx, ← cl_smul _ (hx.smul _)]
    rw [smul_assoc r s x]

end

def dLinear (X : Cx) (R : Type*) [Ring R] [X.Scalar R] (h : i + 1 = j) :
    X.E i →ₗ[R] X.E j where
  __ := X.d h
  map_smul' := d_smul h

@[simp] lemma dLinear_apply [X.Scalar R] (h : i + 1 = j) (x : X.E i) :
    X.dLinear R h x = X.d h x := rfl

/-- Restriction along a ring map. -/
@[implicit_reducible]
def compHom (X : Cx) [X.Scalar S] (f : R →+* S) : X.Scalar R where
  inst _ := Module.compHom _ f
  d_smul _ r _ := d_smul _ (f r) _

/-- The endomorphism action. -/
@[implicit_reducible]
def scalarEnd (X : Cx) : X.Scalar (End X) where
  inst i := {
    smul := fun f x => f.f i x
    smul_add _ := map_add _
    smul_zero _ := map_zero _
    one_smul _ := rfl
    mul_smul _ _ _ := rfl
    add_smul _ _ _ := rfl
    zero_smul _ := rfl }
  d_smul _ f _ := f.comm ..

/-- Action from a ring hom into cochain endomorphisms. -/
@[implicit_reducible]
def Scalar.ofEnd (f : R →+* End X) : X.Scalar R :=
  letI := X.scalarEnd
  X.compHom f

def smulEnd (X : Cx) (R : Type*) [Ring R] [X.Scalar R] : R →+* End X where
  toFun := X.smulMap
  map_zero' := Hom.ext (fun _ _ => zero_smul _ _)
  map_add' _ _ := Hom.ext (fun _ _ => add_smul _ _ _)
  map_one' := Hom.ext (fun _ _ => one_smul _ _)
  map_mul' _ _ := Hom.ext (fun _ _ => mul_smul _ _ _)

@[simp] lemma smulEnd_apply [X.Scalar R] (r : R) :
    (X.smulEnd R r : X ⟶ₖ X) = X.smulMap r := rfl

lemma Scalar.ext {a b : X.Scalar R}
    (h : @Scalar.inst X R _ a = @Scalar.inst X R _ b) : a = b := by
  cases a; cases b; cases h; rfl

instance [∀ i, Subsingleton (Module R (X.E i))] : Subsingleton (X.Scalar R) :=
  ⟨fun _ _ => Scalar.ext (funext fun _ => Subsingleton.elim _ _)⟩

namespace Hom

/-- A cochain map linear along a ring hom. -/
def Semilinear (f : X ⟶ₖ Y) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop :=
  ∀ (i : ℤ) (r : R) (x : X.E i), f.f i (r • x) = σ r • f.f i x

def Linear (f : X ⟶ₖ Y) (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R] : Prop :=
  ∀ (i : ℤ) (r : R) (x : X.E i), f.f i (r • x) = r • f.f i x

variable {f : X ⟶ₖ Y}

section
variable [X.Scalar R] [Y.Scalar S] {σ : R →+* S}

def fSemilinear (f : X ⟶ₖ Y) (h : f.Semilinear σ) (i : ℤ) :
    X.E i →ₛₗ[σ] Y.E i where
  __ := f.f i
  map_smul' := h i

@[simp] lemma fSemilinear_apply (h : f.Semilinear σ) (x : X.E i) :
    f.fSemilinear h i x = f.f i x := rfl

lemma Semilinear.H_smul (h : f.Semilinear σ) (r : R) (a : X.H i) :
    f.H i (r • a) = σ r • f.H i a := by
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  rw [← cl_smul _ hx, H_cl _ (hx.smul _), h, cl_smul _ (hx.map _), H_cl _ hx]

def HSemilinear (f : X ⟶ₖ Y) (h : f.Semilinear σ) (i : ℤ) :
    X.H i →ₛₗ[σ] Y.H i where
  __ := f.H i
  map_smul' := h.H_smul

@[simp] lemma HSemilinear_apply (h : f.Semilinear σ) (x : X.H i) :
    f.HSemilinear h i x = f.H i x := rfl

lemma Semilinear.map_smul (h : f.Semilinear σ) (r : R) (x : X.E i) :
    f.f i (r • x) = σ r • f.f i x := h i r x

lemma Semilinear.comp [Z.Scalar T] {g : Y ⟶ₖ Z} {τ : S →+* T} {ρ : R →+* T}
    [RingHomCompTriple σ τ ρ] (hg : g.Semilinear τ) (hf : f.Semilinear σ) :
    (g.comp f).Semilinear ρ := by
  intro i r x
  simp [hg.map_smul, hf.map_smul, RingHomCompTriple.comp_apply]

@[simp] lemma semilinear_zero : (0 : X ⟶ₖ Y).Semilinear σ := by intro i r x; simp

lemma Semilinear.add {g : X ⟶ₖ Y} (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (f + g).Semilinear σ := by intro i r x; simp [hf.map_smul, hg.map_smul, smul_add]

lemma Semilinear.sub {g : X ⟶ₖ Y} (hf : f.Semilinear σ) (hg : g.Semilinear σ) :
    (f - g).Semilinear σ := by intro i r x; simp [hf.map_smul, hg.map_smul, smul_sub]

lemma Semilinear.neg (hf : f.Semilinear σ) : (-f).Semilinear σ := by
  intro i r x; simp [hf.map_smul]

end

section
variable [X.Scalar R] [Y.Scalar R]

lemma Linear.map_smul (h : f.Linear R) (r : R) (x : X.E i) :
    f.f i (r • x) = r • f.f i x := h i r x

lemma Linear.semi (h : f.Linear R) : f.Semilinear (RingHom.id R) := h

def fLinear (f : X ⟶ₖ Y) (h : f.Linear R) (i : ℤ) : X.E i →ₗ[R] Y.E i :=
  f.fSemilinear h.semi i

@[simp] lemma fLinear_apply (h : f.Linear R) (x : X.E i) : f.fLinear h i x = f.f i x := rfl

lemma Linear.H_smul (h : f.Linear R) (r : R) (a : X.H i) :
    f.H i (r • a) = r • f.H i a :=
  h.semi.H_smul _ _

def HLinear (f : X ⟶ₖ Y) (h : f.Linear R) (i : ℤ) : X.H i →ₗ[R] Y.H i :=
  f.HSemilinear h.semi i

@[simp] lemma HLinear_apply (h : f.Linear R) (x : X.H i) : f.HLinear h i x = f.H i x := rfl

lemma Linear.comp [Z.Scalar R] {g : Y ⟶ₖ Z} (hg : g.Linear R) (hf : f.Linear R) :
    (g.comp f).Linear R :=
  hg.semi.comp hf.semi

@[simp] lemma linear_id : (id X).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_zero : (0 : X ⟶ₖ Y).Linear R := semilinear_zero (σ := RingHom.id R)
lemma Linear.add {g : X ⟶ₖ Y} (hf : f.Linear R) (hg : g.Linear R) :
    (f + g).Linear R := hf.semi.add hg.semi
lemma Linear.sub {g : X ⟶ₖ Y} (hf : f.Linear R) (hg : g.Linear R) :
    (f - g).Linear R := hf.semi.sub hg.semi
lemma Linear.neg (hf : f.Linear R) : (-f).Linear R := hf.semi.neg

end

end Hom

variable {C D : Type*} [Category* C] [Category* D]

/-- An R-action on a diagram. -/
class ScalarF (R : Type*) [Ring R] (P : C ⥤ Cx) where
  [scalar (i : C) : (P.obj i).Scalar R]
  linear {i j : C} (f : i ⟶ j) : (P.map f).Linear R

attribute [implicit_reducible] ScalarF.scalar
attribute [instance low] ScalarF.scalar

@[implicit_reducible]
def ScalarF.comp (R : Type*) [Ring R] (F : D ⥤ C) (P : C ⥤ Cx) [ScalarF R P] :
    ScalarF R (F ⋙ P) where
  scalar i := inferInstanceAs ((P.obj (F.obj i)).Scalar R)
  linear f := ScalarF.linear (F.map f)

@[simp] lemma linear_map (P : C ⥤ Cx) [ScalarF R P] {i j : C} (f : i ⟶ j) :
    (P.map f).Linear R := ScalarF.linear f

/-- A natural transformation between diagrams, possibly in different universes. -/
structure NatX (P : C ⥤ Cx.{u}) (Q : C ⥤ Cx.{v}) where
  app (i : C) : P.obj i ⟶ₖ Q.obj i
  naturality {i j : C} (f : i ⟶ j) :
    (Q.map f).comp (app i) = (app j).comp (P.map f)

variable {P : C ⥤ Cx.{u}} {Q : C ⥤ Cx.{v}} {V : C ⥤ Cx.{w}}

namespace NatX

lemma naturality_apply (α : NatX P Q) {a b : C} (f : a ⟶ b) (x : (P.obj a).E i) :
    (Q.map f).f i ((α.app a).f i x) = (α.app b).f i ((P.map f).f i x) :=
  congrArg (fun g => g.f i x) (α.naturality f)

lemma app_injective : Function.Injective (app : NatX P Q → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : NatX P Q} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (P : C ⥤ Cx) : NatX P P where
  app _ := Hom.id _
  naturality _ := rfl

def comp (β : NatX Q V) (α : NatX P Q) : NatX P V where
  app i := (β.app i).comp (α.app i)
  naturality f := by rw [← Hom.comp_assoc, β.naturality, Hom.comp_assoc, α.naturality, ← Hom.comp_assoc]

@[simp] lemma id_app (i : C) : (id P).app i = Hom.id _ := rfl
@[simp] lemma comp_app (β : NatX Q V) (α : NatX P Q) (i : C) :
    (β.comp α).app i = (β.app i).comp (α.app i) := rfl
@[simp] lemma id_comp (α : NatX P Q) : (id Q).comp α = α := rfl
@[simp] lemma comp_id (α : NatX P Q) : α.comp (id P) = α := rfl
lemma comp_assoc {U : C ⥤ Cx} (γ : NatX V U) (β : NatX Q V) (α : NatX P Q) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

instance : Zero (NatX P Q) := ⟨⟨0, by simp⟩⟩
instance : Add (NatX P Q) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance : Neg (NatX P Q) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance : Sub (NatX P Q) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance : SMul ℕ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp [naturality_apply]⟩⟩
instance : SMul ℤ (NatX P Q) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp [naturality_apply]⟩⟩

instance : AddCommGroup (NatX P Q) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (i : C) : (0 : NatX P Q).app i = 0 := rfl
@[simp] lemma add_app (α β : NatX P Q) (i : C) : (α + β).app i = α.app i + β.app i := rfl
@[simp] lemma neg_app (α : NatX P Q) (i : C) : (-α).app i = -α.app i := rfl
@[simp] lemma sub_app (α β : NatX P Q) (i : C) : (α - β).app i = α.app i - β.app i := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : NatX P Q) (i : C) : (n • α).app i = n • α.app i := rfl

def whisker (α : NatX P Q) (F : D ⥤ C) : NatX (F ⋙ P) (F ⋙ Q) where
  app i := α.app (F.obj i)
  naturality f := α.naturality (F.map f)

@[simp] lemma whisker_app (α : NatX P Q) (F : D ⥤ C) (i : D) :
    (α.whisker F).app i = α.app (F.obj i) := rfl

section
variable {Q : C ⥤ Cx.{u}}

def toNatTrans (α : NatX P Q) : P ⟶ Q where
  app := α.app
  naturality _ _ f := (α.naturality f).symm

def ofNatTrans (α : P ⟶ Q) : NatX P Q where
  app := α.app
  naturality f := (α.naturality f).symm

@[simp] lemma toNatTrans_app (α : NatX P Q) (i : C) :
    α.toNatTrans.app i = α.app i := rfl
@[simp] lemma ofNatTrans_app (α : P ⟶ Q) (i : C) : (ofNatTrans α).app i = α.app i := rfl
@[simp] lemma of_toNatTrans (α : NatX P Q) : ofNatTrans α.toNatTrans = α := rfl
@[simp] lemma to_ofNatTrans (α : P ⟶ Q) : (ofNatTrans α).toNatTrans = α := rfl

end

def Linear (α : NatX P Q) (R : Type*) [Ring R] [ScalarF R P] [ScalarF R Q] : Prop :=
  ∀ i, (α.app i).Linear R

def Semilinear (α : NatX P Q) (σ : R →+* S) [ScalarF R P] [ScalarF S Q] : Prop :=
  ∀ i, (α.app i).Semilinear σ

def Qiso (α : NatX P Q) : Prop := ∀ i, (α.app i).Qiso

end NatX

attribute [local instance] scalarInt

lemma Hom.linear_int (f : X ⟶ₖ Y) : f.Linear ℤ :=
  fun i => map_zsmul (f.f i)

@[implicit_reducible]
def ScalarF.int (P : C ⥤ Cx) : ScalarF ℤ P where
  linear _ := Hom.linear_int _

end OAI.NumberTheory.Transcendence.Cx
