module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.WittVectors
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CartesianCross

/-!
# Cohomology packets

Auxiliary bookkeeping for proving a statement uniformly on cohomology groups
and on cohomology of finite diagrams with cell coefficients (see MixedTate.Cell).
For example, de Rham–crystalline comparisons at this level apply also to
the truncated bar in cosimplicial (product) form. Everything here just
organizes families of semilinear maps. Since we'll also want compatibility
of some comparisons with cup products, we include those operations in
the 'packet'.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory MonoidalCategory

universe u v w
variable {J : Type u} [Category.{v} J]

inductive Stamp (J : Type u) [Category.{v} J]
  | atObj (j : J) (i : ℤ)
  | atCell (W : Cell J) (i : ℤ)

namespace Stamp

inductive Op : (p q : Stamp J) → Type (max 1 u v)
  | single (j i) : Op (.atCell (.single j) i) (.atObj j i)
  | pull {W W' : Cell J} (f : W' ⟶ W) (i) : Op (.atCell W i) (.atCell W' i)
  | shift (W) {i j k : ℤ} (h : i+j=k) :
      Op (.atCell (W.shift i) k) (.atCell W j)

inductive Bin : (p q r : Stamp J) → Type (max 1 u v)
  | internal (x : J) {i j k} (h : i+j=k) :
      Bin (.atObj x i) (.atObj x j) (.atObj x k)
  | cross [CartesianMonoidalCategory J] (W W' : Cell J) {i j k} (h : i+j=k) :
      Bin (.atCell W i) (.atCell W' j) (.atCell (W ⊗ W') k)

end Stamp

/-- Just data: modules with unary and binary operations and unit. -/
structure Packet (J : Type u) [Category.{v} J] (R : Type) [CommRing R] where
  atS (p : Stamp J) : Type*
  [group (p) : AddCommGroup (atS p)]
  [scalar (p) : Module R (atS p)]
  one (x : J) : atS (.atObj x 0)
  act {p q} (u : Stamp.Op p q) : atS p →ₗ[R] atS q
  mul {p q r} (b : Stamp.Bin p q r) : atS p →ₗ[R] atS q →ₗ[R] atS r

namespace Packet

attribute [instance] group scalar

variable {R S T V : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing V]

abbrev H (A : Packet J R) (x : J) (i : ℤ) := A.atS (.atObj x i)
abbrev HC (A : Packet J R) (W : Cell J) (i : ℤ) := A.atS (.atCell W i)

structure Map (A : Packet J R) (B : Packet J S) where
  scal : R →+* S
  atS (p) : A.atS p →ₛₗ[scal] B.atS p
  one (x) : atS _ (A.one x) = B.one x
  act {p q} (u : Stamp.Op p q) (a) :
    atS _ (A.act u a) = B.act u (atS _ a)
  mul {p q r} (b : Stamp.Bin p q r) (a c) :
    atS _ (A.mul b a c) = B.mul b (atS _ a) (atS _ c)

def id (A : Packet J R) : Map A A where
  scal := .id _
  atS _ := .id
  one _ := rfl
  act _ _ := rfl
  mul _ _ _ := rfl

variable {A : Packet J R} {B : Packet J S} {C : Packet J T} {D : Packet J V}

namespace Map

abbrev H (f : Map A B) (x i) := f.atS (.atObj x i)
abbrev HC (f : Map A B) (W i) := f.atS (.atCell W i)

lemma ext {f g : Map A B} (s : f.scal = g.scal)
    (h : ∀ p x, f.atS p x = g.atS p x) : f = g := by
  cases f; cases g; cases s
  congr
  funext p
  exact LinearMap.ext (h p)

lemma congr {f g : Map A B} (h : f = g) (p x) : f.atS p x = g.atS p x := h ▸ rfl

local instance (σ : R →+* S) (τ : S →+* T) :
    RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩

def comp (g : Map B C) (f : Map A B) : Map A C where
  scal := g.scal.comp f.scal
  atS p := (g.atS p).comp (f.atS p)
  one _ := by rw [LinearMap.comp_apply, f.one, g.one]
  act _ _ := by rw [LinearMap.comp_apply, f.act, g.act]; rfl
  mul _ _ _ := by rw [LinearMap.comp_apply, f.mul, g.mul]; rfl

lemma comp_assoc (h : Map C D) (g : Map B C) (f : Map A B) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] lemma comp_id (f : Map A B) : f.comp A.id = f := rfl
@[simp] lemma id_comp (f : Map A B) : B.id.comp f = f := rfl

lemma comp_apply (g : Map B C) (f : Map A B) (p x) :
    (g.comp f).atS p x = g.atS p (f.atS p x) := rfl

def Mono (f : Map A B) : Prop := ∀ p, Function.Injective (f.atS p)

lemma Mono.cancel {g : Map B C} (hg : g.Mono)
    {f f' : Map A B} (s : f.scal = f'.scal)
    (eq : g.comp f = g.comp f') : f = f' :=
  ext s (fun p x => hg p (congr eq p x))

def Bij (f : Map A B) : Prop := ∀ p, Function.Bijective (f.atS p)

/-- Map exhibits scalar extension. -/
def BC (f : Map A B) : Prop := ∀ p, IsBC f.scal (f.atS p)

lemma bc_iff {f : Map A B} (s : Function.Bijective f.scal) :
    f.BC ↔ f.Bij := forall_congr' fun _ => IsBC.iff_bijective _ s

lemma bc_id : A.id.BC := (bc_iff Function.bijective_id).mpr fun _ =>
  Function.bijective_id

namespace BC

lemma comp {f : Map A B} {g : Map B C} (hg : g.BC) (hf : f.BC) :
    (g.comp f).BC := fun p => (hg p).comp (hf p)

lemma of_comp {f : Map A B} {g : Map B C} (hf : f.BC) (h : (g.comp f).BC) :
    g.BC := fun p => (hf p).of_comp _ (h p)

variable {f : Map A B}

lemma cancel (hf : f.BC) {g g' : Map B C} (s : g.scal = g'.scal)
    (eq : g.comp f = g'.comp f) : g = g' := by
  cases g; cases g'; cases s
  exact ext rfl fun p x => DFunLike.congr_fun
    ((hf p).ext (congr eq p)) x

/-- Base-change lifting. -/
def lift (hf : f.BC) (g : Map A C) (τ : S →+* T)
    (s : τ.comp f.scal = g.scal) : Map B C := by
  let val (p) := (hf p).liftₛₗ τ
    { (g.atS p).toAddMonoidHom with
      map_smul' := fun t x => (g.atS p).map_smulₛₗ t x |>.trans (by rw [s]; rfl) }
  have val_f (p x) : val p (f.atS p x) = g.atS p x := IsBC.liftₛₗ_apply ..
  refine ⟨τ, val, fun x => by rw [← f.one, val_f, g.one], ?_, ?_⟩
  · intro p q u x
    induction x using (hf p).induction with
    | smul t x => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, ← f.act, val_f, val_f, g.act]
    | add x y hx hy => simp only [map_add, hx, hy]
  intro p q r b x y
  induction x using (hf p).induction with
  | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz]
  | smul t x =>
    rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, map_smulₛₗ, map_smul, LinearMap.smul_apply]
    congr 1
    induction y using (hf q).induction with
    | add y z hy hz => simp only [map_add, hy, hz]
    | smul u y =>
      rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, ← f.mul,
        val_f, val_f, val_f, g.mul]

lemma lift_comp (hf : f.BC) (g : Map A C) (τ : S →+* T)
    (s : τ.comp f.scal = g.scal) : (hf.lift g τ s).comp f = g :=
  ext s fun p _ => (hf p).liftₛₗ_apply ..

lemma lift_bc (hf : f.BC) {g : Map A C} (hg : g.BC) (τ : S →+* T)
    (s : τ.comp f.scal = g.scal) : (hf.lift g τ s).BC :=
  hf.of_comp (by rw [lift_comp]; exact hg)

end BC
end Map

section

open scoped TensorProduct

variable [Algebra R S]
variable (A S)

def pair {p q r} (b : Stamp.Bin p q r) :
    A.atS p →ₛₗ[algebraMap R S] A.atS q →ₛₗ[algebraMap R S] S ⊗[R] A.atS r where
  toFun x := (IsBC.tensor R S (A.atS r)).linearMap.comp (A.mul b x)
  map_add' := by intros; ext; simp [TensorProduct.tmul_add]
  map_smul' := by intros; ext; simp

def tensor : Packet J S where
  atS p := S ⊗[R] A.atS p
  one x := 1 ⊗ₜ[R] (A.one x)
  act u := (IsBC.tensor R S _).lift ((IsBC.tensor R S _).linearMap.comp (A.act u))
  mul b := (IsBC.tensor R S _).lift ((IsBC.tensor R S _).lift (pair S A b).flip).flip

def tensorIn : Map A (tensor S A) where
  scal := algebraMap R S
  atS p := (IsBC.tensor R S (A.atS p)).linearMap
  one _ := rfl
  act u x := ((IsBC.tensor R S _).lift_apply
    ((IsBC.tensor R S _).linearMap.comp (A.act u)) x).symm
  mul {p q r} b x y := by
    change 1 ⊗ₜ[R] (A.mul b x y) = ((IsBC.tensor R S _).lift
      ((IsBC.tensor R S _).lift (pair S A b).flip).flip) ((TensorProduct.mk R S _ 1) x) ((TensorProduct.mk R S _ 1) y)
    rw [(IsBC.tensor R S _).lift_apply _ x, LinearMap.flip_apply, (IsBC.tensor R S _).lift_apply _ y]
    rfl

end

variable (A) (σ : R →+* S)

/-- Extension of scalars. -/
def extend : Packet J S :=
  letI := σ.toAlgebra
  tensor S A

def enter : Map A (A.extend σ) :=
  letI := σ.toAlgebra
  tensorIn S A

lemma base : (A.enter σ).BC :=
  letI := σ.toAlgebra
  fun _ => IsBC.tensor R S _

variable {A σ} {τ : T →+* V}

def Map.extend (f : Map A C) (φ : S →+* V) (s : φ.comp σ = τ.comp f.scal) :
    Map (A.extend σ) (C.extend τ) :=
  (A.base σ).lift ((C.enter τ).comp f) φ s

lemma Map.extend_enter (f : Map A C) (φ : S →+* V) (s : φ.comp σ = τ.comp f.scal) :
    (f.extend φ s).comp (A.enter σ) = (C.enter τ).comp f :=
  Map.BC.lift_comp ..

end Packet

open Opposite

variable {R S T V : Type} [CommRing R] [CommRing S] [CommRing T] [CommRing V]

lemma H_square' {X : Cx} {Y : Cx} {Z : Cx} {U : Cx}
    {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {a : X ⟶ₖ U} {b : U ⟶ₖ Z}
    (h : g.comp f = b.comp a) (i x) : g.H i (f.H i x) = b.H i (a.H i x) :=
  DFunLike.congr_fun (by rw [← Cx.Hom.comp_H, h, Cx.Hom.comp_H] :
    (g.H i).comp (f.H i) = (b.H i).comp (a.H i)) x

/-- Diagram of cochain complexes with products. -/
structure Panel (J : Type u) [Category.{v} J] (R : Type) [CommRing R] where
  obj : J → Cup.{w} R
  res {i j : J} (f : i ⟶ j) : (obj j).cx ⟶ₖ (obj i).cx
  res_ok {i j} (f : i ⟶ j) : (obj j).Maps (obj i) (.id _) (res f)
  res_id (i) : res (𝟙 i) = .id _
  res_comp {i j k} (f : i ⟶ j) (g : j ⟶ k) : res (f ≫ g) = (res f).comp (res g)

namespace Panel

variable (P : Panel J R)

def functor : Jᵒᵖ ⥤ Cx where
  obj x := (P.obj (unop x)).cx
  map f := P.res f.unop
  map_id _ := P.res_id _
  map_comp f g := P.res_comp g.unop f.unop

instance : Cx.ScalarF R P.functor where
  scalar x := (P.obj (unop x)).scalar
  linear f := (P.res_ok f.unop).semi

def pair : Cx.PairingF P.functor P.functor P.functor where
  app x := (P.obj x.unop).prod
  naturality f := (P.res_ok f.unop).prod

lemma bilinear : P.pair.Bilinear R := fun x => (P.obj x.unop).bilinear

def spot (p : Stamp J) : ModuleCat R :=
  match p with
  | .atObj j i => ModuleCat.of R ((P.obj j).cx.H i)
  | .atCell W i => ModuleCat.of R ((W.coh P.functor).H i)

def packet : Packet J R where
  atS p := P.spot p
  one x := (P.obj x).hone
  act u := match u with
  | .shift W h => (W.HShiftLinear P.functor R h).toLinearMap
  | .single x i => Cx.Hom.HLinear _ (Cell.cohSingleIso_linear P.functor R x) i
  | .pull f i => Cx.Hom.HLinear _ (Cell.pull_linear P.functor R f) i
  mul b := match b with
  | .internal x h => (P.obj x).prod.HLinear (P.obj x).bilinear h
  | @Stamp.Bin.cross _ _ inst W W' _ _ _ h => (P.pair.cross.cell W W').HLinear P.bilinear.cross.cell h

/-- Compatible family of maps. -/
structure Map (Q : Panel J S) where
  scal : R →+* S
  app (j) : (P.obj j).cx ⟶ₖ (Q.obj j).cx
  ok (j) : (P.obj j).Maps (Q.obj j) scal (app j)
  nat {i j : J} (f : i ⟶ j) :
    (Q.res f).comp (app j) = (app i).comp (P.res f)

namespace Map

variable {P} {Q : Panel J S} {W : Panel J T}

def trans (f : Map P Q) : Cx.NatX P.functor Q.functor where
  app x := f.app x.unop
  naturality a := f.nat a.unop

lemma pairs (f : Map P Q) : P.pair.Maps Q.pair f.trans f.trans f.trans :=
  fun x => (f.ok x.unop).prod

lemma semilinear (f : Map P Q) : f.trans.Semilinear f.scal :=
  fun x => (f.ok x.unop).semi

attribute [local irreducible] Cell.coh Cx.H Cell.cohSingleIso Cell.pull Cell.cohNat

def value (f : Map P Q) : P.packet.Map Q.packet where
  scal := f.scal
  atS p := match p with
  | .atObj j i => (f.app j).HSemilinear (f.ok j).semi i
  | .atCell Y i => (Y.cohNat f.trans).HSemilinear (Cell.cohNat_semilinear f.semilinear) i
  one x := (f.ok x).hone
  act u := by
    cases u with
    | single x i => intro a; exact H_square' (Cell.cohSingleIso_nat _ f.trans x).symm i a
    | shift Y h => intro a; exact (Cell.HShift_nat _ h f.trans a).symm
    | pull u i => intro a; exact H_square' (Cell.cohNat_naturality f.trans u).symm i a
  mul b := by
    cases b with
    | internal x h => intro a b; exact (f.ok x).prod.H h a b
    | cross Y Z h => intro a b; exact f.pairs.cross.cell.H h a b

lemma ext {f g : Map P Q} (s : f.scal = g.scal) (h : ∀ j, f.app j = g.app j) : f = g := by
  cases f; cases g; cases s
  cases funext h; rfl

def comp (g : Map Q W) (f : Map P Q) : Map P W where
  scal := g.scal.comp f.scal
  app j := (g.app j).comp (f.app j)
  ok j := (g.ok j).comp (f.ok j)
  nat a := by rw [← Cx.Hom.comp_assoc, g.nat, Cx.Hom.comp_assoc, f.nat]; rfl

lemma value_comp (g : Map Q W) (f : Map P Q) :
    g.value.comp f.value = (g.comp f).value := by
  refine Packet.Map.ext rfl ?_
  intro p x
  cases p with
  | atObj j i =>
    exact DFunLike.congr_fun ((g.app j).comp_H (f.app j) i).symm x
  | atCell Y i =>
    change _ = (Y.cohNat (g.trans.comp f.trans)).H i x
    rw [Cell.cohNat_comp, Cx.Hom.comp_H]; rfl

lemma value_comp_eq {g : Map Q W} {f : Map P Q} {h : Map P W}
    (s : g.scal.comp f.scal = h.scal) (e : ∀ j, (g.app j).comp (f.app j) = h.app j) :
    g.value.comp f.value = h.value :=
  (value_comp g f).trans (congrArg value (ext s e))

lemma value_id {f : Map P P} (s : f.scal = .id _) (e : ∀ j, f.app j = .id _) :
    f.value = P.packet.id := by
  refine Packet.Map.ext s ?_
  intro p x
  cases p with
  | atObj j i =>
    change (f.app j).H i x = x
    rw [e, Cx.Hom.id_H]; rfl
  | atCell Y i =>
    have et : f.trans = .id _ := Cx.NatX.ext (fun x => e x.unop)
    change (Y.cohNat f.trans).H i x = x
    rw [et, Cell.cohNat_id, Cx.Hom.id_H]; rfl

lemma value_square {Q' : Panel J V}
    {f : Map P Q} {g : Map Q W} {f' : Map P Q'} {g' : Map Q' W}
    (s : g.scal.comp f.scal = g'.scal.comp f'.scal)
    (e : ∀ j, (g.app j).comp (f.app j) = (g'.app j).comp (f'.app j)) :
    g.value.comp f.value = g'.value.comp f'.value :=
  (value_comp_eq (h := g'.comp f') s e).trans (value_comp g' f').symm

end Map

end Panel

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
