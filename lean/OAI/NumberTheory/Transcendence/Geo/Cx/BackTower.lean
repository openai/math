module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Tower
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Abel

/-!
# Backward towers and sum totalization

Variant of `Tower` in nonpositive horizontal degrees, totalizing by direct sums.
Column `p` is in horizontal degree `-p`.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

/-- A complex of complexes, in nonpositive horizontal degrees. -/
structure BackTower (X : ℕ → Cx.{u}) where
  d (p : ℕ) : X (p+1) ⟶ₖ X p
  d_d (p : ℕ) : (d p).comp (d (p+1)) = 0

attribute [simp] BackTower.d_d

namespace BackTower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : BackTower X} {U : BackTower Y} {V : BackTower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

@[simp] lemma d_d_f (T : BackTower X) (p : ℕ) (x : (X (p+2)).E i) :
    (T.d p).f i ((T.d (p+1)).f i x) = 0 := Hom.congr_f (T.d_d p) x

@[simp] lemma d_d_H (T : BackTower X) (p : ℕ) (x : (X (p+2)).H i) :
    (T.d p).H i ((T.d (p+1)).H i x) = 0 := by simpa [-d_d] using Hom.congr_H (T.d_d p) x

structure Hom (T : BackTower X) (U : BackTower Y) where
  app (p : ℕ) : X p ⟶ₖ Y p
  comm (p : ℕ) : (U.d p).comp (app (p+1)) = (app p).comp (T.d p)

class IsLinear (T : BackTower X) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] : Prop where
  linear (p : ℕ) : (T.d p).Linear R

@[simp] lemma linear_d (T : BackTower X) [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) : (T.d p).Linear R :=
  IsLinear.linear p

@[simp] lemma d_f_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X (p+1)).E i) :
    (T.d p).f i (r • x) = r • (T.d p).f i x := linear_d ..

@[simp] lemma d_H_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X (p+1)).H i) :
    (T.d p).H i (r • x) = r • (T.d p).H i x := (linear_d T p).H_smul ..

attribute [local instance] Cx.scalarInt in
lemma linear_int (T : BackTower X) : T.IsLinear ℤ where
  linear _ := Cx.Hom.linear_int _

namespace Hom

@[simp] lemma comm_f (f : T.Hom U) (p : ℕ) (x : (X (p+1)).E i) :
    (U.d p).f i ((f.app (p+1)).f i x) = (f.app p).f i ((T.d p).f i x) :=
  Cx.Hom.congr_f (f.comm p) x

@[simp] lemma comm_H (f : T.Hom U) (p : ℕ) (x : (X (p+1)).H i) :
    (U.d p).H i ((f.app (p+1)).H i x) = (f.app p).H i ((T.d p).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm p) x

lemma app_injective : Function.Injective (app : Hom T U → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : Hom T U} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (T : BackTower X) : Hom T T where
  app _ := Cx.Hom.id _
  comm _ := rfl

def comp (β : Hom U V) (α : Hom T U) : Hom T V where
  app p := (β.app p).comp (α.app p)
  comm f := by rw [← Cx.Hom.comp_assoc, β.comm, Cx.Hom.comp_assoc, α.comm, ← Cx.Hom.comp_assoc]

@[simp] lemma id_app (p : ℕ) : (id T).app p = Cx.Hom.id _ := rfl
@[simp] lemma comp_app (β : Hom U V) (α : Hom T U) (p : ℕ) :
    (β.comp α).app p = (β.app p).comp (α.app p) := rfl
@[simp] lemma id_comp (α : Hom T U) : (id U).comp α = α := rfl
@[simp] lemma comp_id (α : Hom T U) : α.comp (id T) = α := rfl
lemma comp_assoc {A : ℕ → Cx} {W : BackTower A} (γ : Hom V W) (β : Hom U V) (α : Hom T U) :
    (γ.comp β).comp α = γ.comp (β.comp α) := rfl

instance : Zero (Hom T U) := ⟨⟨0, by simp⟩⟩
instance : Add (Hom T U) :=
  ⟨fun α β => ⟨α.app + β.app, fun _ => by ext; simp⟩⟩
instance : Neg (Hom T U) :=
  ⟨fun α => ⟨-α.app, fun _ => by ext; simp⟩⟩
instance : Sub (Hom T U) :=
  ⟨fun α β => ⟨α.app - β.app, fun _ => by ext; simp⟩⟩
instance : SMul ℕ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩
instance : SMul ℤ (Hom T U) :=
  ⟨fun n α => ⟨n • α.app, fun _ => by ext; simp⟩⟩

instance : AddCommGroup (Hom T U) :=
  Function.Injective.addCommGroup app app_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma zero_app (p : ℕ) : (0 : Hom T U).app p = 0 := rfl
@[simp] lemma add_app (α β : Hom T U) (p : ℕ) : (α + β).app p = α.app p + β.app p := rfl
@[simp] lemma neg_app (α : Hom T U) (p : ℕ) : (-α).app p = -α.app p := rfl
@[simp] lemma sub_app (α β : Hom T U) (p : ℕ) : (α - β).app p = α.app p - β.app p := rfl
@[simp] lemma nsmul_app (n : ℕ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl
@[simp] lemma zsmul_app (n : ℤ) (α : Hom T U) (p : ℕ) : (n • α).app p = n • α.app p := rfl

def Linear (f : T.Hom U) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] : Prop :=
  ∀ p, (f.app p).Linear R

def Semilinear (f : T.Hom U) (σ : R →+* S) [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar S] : Prop :=
  ∀ p, (f.app p).Semilinear σ

end Hom

/-! ## Total -/

/-- Vertical degree. Kept as `bdeg` to shield the dependent occurrences
from definitional simplification (cast through addition). -/
abbrev bdeg (i : ℤ) (p : ℕ) : ℤ := i + p

/-- Solve vertical degree equations. Open `OAI.NumberTheory.Transcendence.Cx.BackTower` to use. -/
scoped macro "bomega" : tactic =>
  `(tactic| ((try dsimp only [bdeg] at *); omega))

abbrev Entries (_ : BackTower X) (i : ℤ) := Π₀ p : ℕ, (X p).E (bdeg i p)

open Filter

lemma finite_aux (x : T.Entries i) : ∀ᶠ p in atTop, x p = 0 := by
  rw [← Nat.cofinite_eq_atTop]
  exact DFinsupp.finite_support x

def packAux (T : BackTower X) (x : ∀ p, (X p).E (bdeg i p))
    (h : ∀ᶠ p in atTop, x p = 0) : T.Entries i where
  toFun := x
  support' := by
    rw [← Nat.cofinite_eq_atTop] at h
    have h' : {p | x p ≠ 0}.Finite := h
    exact Trunc.mk ⟨h'.toFinset.val, fun p => or_iff_not_imp_right.mpr fun hp =>
      Finset.mem_val.mpr (h'.mem_toFinset.mpr hp)⟩

def horAux (T : BackTower X) (h : i+1=j) : T.Entries i →+ T.Entries j where
  toFun x := T.packAux (fun p => (X p).reindex (by bomega) ((T.d p).f _ (x (p+1)))) <| by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (finite_aux x)] with p hp
    simp [hp]
  map_zero' := DFinsupp.ext fun p => by simp [packAux]
  map_add' x y := DFinsupp.ext fun p => by simp [packAux]

def verAux (T : BackTower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  DFinsupp.mapRange.addMonoidHom (fun p => sign p • (X p).d (by bomega))

@[simp] lemma horAux_apply (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.horAux h x p = (X p).reindex (by bomega) ((T.d p).f _ (x (p+1))) := rfl
@[simp] lemma verAux_apply (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.verAux h x p = sign p • (X p).d (by bomega) (x p) := rfl

/-- Sum total, differential `d_h + sign p • d_v`. -/
@[implicit_reducible] def tot (T : BackTower X) : Cx where
  E i := .of (T.Entries i)
  d h := T.horAux h + T.verAux h
  d_d {i j k} h g x := by
    change (T.horAux g + T.verAux g) ((T.horAux h + T.verAux h) x) = 0
    ext p
    simp [← Cx.Hom.comm]

def eval (p : ℕ) : T.tot.E i →+ (X p).E (bdeg i p) := DFinsupp.evalAddMonoidHom p

lemma finite (x : T.tot.E i) : ∀ᶠ p in atTop, eval p x = 0 := finite_aux (T := T) x

def pack (T : BackTower X) (x : ∀ p, (X p).E (bdeg i p))
    (h : ∀ᶠ p in atTop, x p = 0) : T.tot.E i := T.packAux x h

@[simp] lemma eval_pack (x : ∀ p, (X p).E (bdeg i p)) (h : ∀ᶠ p in atTop, x p = 0) (p : ℕ) :
    eval p (T.pack x h) = x p := rfl

@[ext] lemma tot_ext {x y : T.tot.E i} (h : ∀ p, eval p x = eval p y) : x = y :=
  DFinsupp.ext h

@[simp] lemma eval_reindex (p : ℕ) (h : i=j) (x : T.tot.E i) :
    eval p (T.tot.reindex h x) = (X p).reindex (by bomega) (eval p x) := by subst j; rfl

/-- Horizontal part. -/
def hor (T : BackTower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.horAux h
/-- Vertical part (signed). -/
def ver (T : BackTower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.verAux h

@[simp] lemma eval_hor (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval p (T.hor h x) =
      (X p).reindex (by bomega) ((T.d p).f _ (eval (p+1) x)) := rfl
@[simp] lemma eval_ver (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval p (T.ver h x) = sign p • (X p).d (by bomega) (eval p x) := rfl

lemma tot_d (T : BackTower X) (h : i+1=j) :
    T.tot.d h = T.hor h + T.ver h := rfl

@[simp] lemma eval_d (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval p (T.tot.d h x) = (X p).reindex (by bomega) ((T.d p).f _ (eval (p+1) x)) +
      sign p • (X p).d (by bomega) (eval p x) := rfl

/-- Include one entry. -/
def entry (T : BackTower X) (p : ℕ) (h : j = bdeg i p) : (X p).E j →+ T.tot.E i :=
  (DFinsupp.singleAddHom _ p).comp ((X p).reindex h)

@[simp] lemma eval_entry (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    eval p (T.entry p h x) = (X p).reindex h x :=
  DFinsupp.single_eq_same (β := fun p => (X p).E (bdeg i p))

@[simp] lemma eval_entry_ne (hne : q ≠ p) (h : j = bdeg i p) (x : (X p).E j) :
    eval q (T.entry p h x) = 0 :=
  DFinsupp.single_eq_of_ne (β := fun p => (X p).E (bdeg i p)) hne

@[simp] lemma entry_reindex (p : ℕ) (g : k=j) (h : j = bdeg i p) (x : (X p).E k) :
    T.entry p h ((X p).reindex g x) = T.entry p (g.trans h) x := by subst k; rfl

@[simp] lemma reindex_entry (g : i=k) (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    T.tot.reindex g (T.entry p h x) = T.entry p (by bomega) x := by subst k; rfl

lemma ver_entry (g : i+1=k) (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    T.ver g (T.entry p h x) = sign p • T.entry p rfl ((X p).d (by bomega) x) := by
  ext q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

lemma hor_entry_zero (g : i+1=k) (h : j = bdeg i 0) (x : (X 0).E j) :
    T.hor g (T.entry 0 h x) = 0 := by ext; simp

lemma hor_entry_succ (g : i+1=k) (p : ℕ) (h : j = bdeg i (p+1)) (x : (X (p+1)).E j) :
    T.hor g (T.entry (p+1) h x) = T.entry p (by bomega) ((T.d p).f _ x) := by
  ext q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

lemma d_entry_zero (g : i+1=k) (h : j = bdeg i 0) (x : (X 0).E j) :
    T.tot.d g (T.entry 0 h x) = T.entry 0 rfl ((X 0).d (by bomega) x) := by
  simp [tot_d, hor_entry_zero, ver_entry]

lemma d_entry_succ (g : i+1=k) (p : ℕ) (h : j = bdeg i (p+1)) (x : (X (p+1)).E j) :
    T.tot.d g (T.entry (p+1) h x) =
      T.entry p (by bomega) ((T.d p).f _ x) -
        sign p • T.entry (p+1) rfl ((X (p+1)).d (by bomega) x) := by
  simp [tot_d, hor_entry_succ, ver_entry, sub_eq_add_neg]

lemma surjective_eval (T : BackTower X) (p : ℕ) (i : ℤ) :
    Function.Surjective (eval (T := T) (i := i) p) :=
  fun x => ⟨T.entry p rfl x, by simp⟩

lemma subsingleton_tot (h : ∀ p, Subsingleton ((X p).E (bdeg i p))) :
    Subsingleton (T.tot.E i) :=
  ⟨fun _ _ => tot_ext (fun _ => Subsingleton.elim _ _)⟩

lemma isLE_tot {b : ℤ} (h : ∀ p, (X p).IsLE b) : T.tot.IsLE b :=
  fun _ _ => subsingleton_tot (fun p => h p _ (by bomega))

section
variable [∀ p, (X p).Scalar R] [T.IsLinear R]

instance scalarTot : T.tot.Scalar R where
  inst i := (inferInstance : Module R (T.Entries i))
  d_smul {i j} h r x := by
    let : ∀ n, Module R (T.tot.E n) := fun n => (inferInstance : Module R (T.Entries n))
    have step (n : ℤ) (p : ℕ) (y : T.tot.E n) : eval p (r • y) = r • eval p y := rfl
    ext p
    rw [eval_d, step, step, step, eval_d, d_f_smul, reindex_smul,
      d_smul, smul_comm (sign _), smul_add]

@[simp] lemma eval_smul (p : ℕ) (r : R) (x : T.tot.E i) :
    eval p (r • x) = r • eval p x := rfl

@[simp] lemma entry_smul (p : ℕ) (h : j = bdeg i p) (r : R) (x : (X p).E j) :
    T.entry p h (r • x) = r • T.entry p h x := by
  ext q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

end

instance smulCommTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S]
    [∀ p, SMulCommClass R S ((X p).E (bdeg i p))] :
    SMulCommClass R S (T.tot.E i) := (inferInstance : SMulCommClass R S (T.Entries i))

instance isScalarTowerTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S] [SMul R S]
    [∀ p, IsScalarTower R S ((X p).E (bdeg i p))] :
    IsScalarTower R S (T.tot.E i) := (inferInstance : IsScalarTower R S (T.Entries i))

/-! ## Mapping -/

@[elab_as_elim] lemma induction {P : T.tot.E i → Prop} (x : T.tot.E i)
    (zero : P 0) (entry : ∀ p x, P (T.entry p rfl x))
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  DFinsupp.induction (p := P) x zero (fun _ _ _ _ _ => add _ _ (entry ..))

variable {G : Type*} [AddCommGroup G]

def packAdd (T : BackTower X) (f : ∀ p, G →+ (X p).E (bdeg i p))
    (hf : ∀ x, ∀ᶠ p in atTop, f p x = 0) : G →+ T.tot.E i where
  toFun x := T.pack (fun p => f p x) (hf x)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

@[simp] lemma eval_packAdd (f : ∀ p, G →+ (X p).E (bdeg i p))
    (hf : ∀ x, ∀ᶠ p in atTop, f p x = 0) (x : G) (p : ℕ) :
    eval p (T.packAdd f hf x) = f p x := rfl

def liftAdd (T : BackTower X) (f : ∀ p, (X p).E (bdeg i p) →+ G) :
    T.tot.E i →+ G := DFinsupp.liftAddHom f

@[simp] lemma liftAdd_entry (f : ∀ p, (X p).E (bdeg i p) →+ G)
    (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    T.liftAdd f (T.entry p h x) = f p ((X p).reindex h x) :=
  DFinsupp.liftAddHom_apply_single ..

lemma hom_ext {A : Cx} {f g : T.tot ⟶ₖ A}
    (h : ∀ i p x, f.f i (T.entry p rfl x) = g.f i (T.entry p rfl x)) : f = g := by
  apply Cx.Hom.ext
  intro i y
  induction y using BackTower.induction with
  | zero => simp
  | entry => exact h ..
  | add => simp [*]

namespace Hom

def tot (f : T.Hom U) : T.tot ⟶ₖ U.tot where
  f _ := U.packAdd (fun p => ((f.app p).f _).comp (eval p)) <| by
    intro x
    filter_upwards [finite x] with p hp
    simp [hp]
  comm _ _ := by ext; simp

@[simp] lemma eval_tot (p : ℕ) (f : T.Hom U) (x : T.tot.E i) :
    eval p (f.tot.f _ x) = (f.app p).f _ (eval p x) := rfl

lemma tot_entry (f : T.Hom U) (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    f.tot.f _ (T.entry p h x) = U.entry p h ((f.app p).f _ x) := by
  ext q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

@[simp] lemma tot_id : (id T).tot = Cx.Hom.id _ := by ext; simp
@[simp] lemma tot_comp (g : U.Hom V) (f : T.Hom U) :
    (g.comp f).tot = g.tot.comp f.tot := by ext; simp
@[simp] lemma tot_zero : (0 : T.Hom U).tot = 0 := by ext; simp
@[simp] lemma tot_add (f g : T.Hom U) : (f+g).tot = f.tot + g.tot := by ext; simp
@[simp] lemma tot_sub (f g : T.Hom U) : (f-g).tot = f.tot - g.tot := by ext; simp
@[simp] lemma tot_neg (f : T.Hom U) : (-f).tot = -f.tot := by ext; simp

lemma Semilinear.tot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Y p).Scalar S] [U.IsLinear S]
    {σ : R →+* S} {f : T.Hom U} (h : f.Semilinear σ) : f.tot.Semilinear σ :=
  fun _ _ _ => tot_ext fun _ => h ..

lemma Linear.tot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Y p).Scalar R] [U.IsLinear R]
    {f : T.Hom U} (h : f.Linear R) : f.tot.Linear R :=
  fun _ _ _ => tot_ext fun _ => h ..

lemma injective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Injective ((f.app p).f (bdeg i p))) :
    Function.Injective (f.tot.f i) := fun _ _ e =>
  tot_ext fun p => h p (congrArg (eval p) e)

lemma range_tot (f : T.Hom U) (y : U.tot.E i) :
    y ∈ Set.range (f.tot.f i) ↔ ∀ p, eval p y ∈ Set.range ((f.app p).f _) := by
  constructor
  · rintro ⟨x,rfl⟩ p
    exact ⟨_,rfl⟩
  intro h
  have aux (p : ℕ) : ∃ x, (f.app p).f _ x = eval p y ∧ (eval p y = 0 → x = 0) := by
    by_cases e : eval p y = 0
    · exact ⟨0, by simp [e]⟩
    · simpa [e] using (h p)
  choose x hx he using aux
  exact ⟨T.pack x ((finite y).mono he), tot_ext hx⟩

lemma surjective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Surjective ((f.app p).f (bdeg i p))) :
    Function.Surjective (f.tot.f i) := fun _ => (f.range_tot _).mpr (fun p => h p _)

lemma bijective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Bijective ((f.app p).f (bdeg i p))) :
    Function.Bijective (f.tot.f i) :=
  ⟨f.injective_tot i (fun p => (h p).1), f.surjective_tot i (fun p => (h p).2)⟩

lemma exact_tot (f : T.Hom U) (g : U.Hom V) (i : ℤ)
    (h : ∀ p, Function.Exact ((f.app p).f (bdeg i p)) ((g.app p).f (bdeg i p))) :
    Function.Exact (f.tot.f i) (g.tot.f i) := by
  intro y
  constructor
  · intro e
    exact (f.range_tot y).mpr fun p => (h p _).mp (congrArg (eval p) e)
  · rintro ⟨x,rfl⟩
    ext p
    exact (h p _).mpr ⟨_,rfl⟩

lemma shortExact_tot (f : T.Hom U) (g : U.Hom V)
    (h : ∀ p, ShortExact (f.app p) (g.app p)) :
    ShortExact f.tot g.tot where
  inj _ := f.injective_tot _ (fun p => (h p).inj _)
  exact _ := exact_tot f g _ (fun p => (h p).exact _)
  surj _ := g.surjective_tot _ (fun p => (h p).surj _)

end Hom

/-! ## Edge -/

def ι (T : BackTower X) : X 0 ⟶ₖ T.tot where
  f _ := T.entry 0 (by bomega)
  comm _ _ := by ext p; cases p <;> simp

@[simp] lemma ι_f_apply (x : (X 0).E i) :
    T.ι.f _ x = T.entry 0 (by bomega) x := rfl

@[simp] lemma tot_ι (f : T.Hom U) : f.tot.comp T.ι = U.ι.comp (f.app 0) :=
  Cx.Hom.ext fun _ => f.tot_entry 0 _

@[simp] lemma linear_ι [∀ p, (X p).Scalar R] [T.IsLinear R] : T.ι.Linear R := by intro i r x; simp

def ιHomotopy (T : BackTower X) : Homotopy (T.ι.comp (T.d 0)) 0 where
  s _ := T.entry 1 (by bomega)
  s_d _ _ := by ext p; match p with | 0 => simp | 1 => simp | _+2 => simp

@[simp] lemma ι_d_H (x : (X 1).H i) : T.ι.H i ((T.d 0).H i x) = 0 := by
  simpa using DFunLike.congr_fun (T.ιHomotopy.H_eq i) x

variable {Z : Cx} {Z' : Cx}

def aug (T : BackTower X) (a : X 0 ⟶ₖ Z) (w : a.comp (T.d 0) = 0) : T.tot ⟶ₖ Z where
  f _ := (Z.reindex (by bomega)).comp ((a.f _).comp (eval 0))
  comm h x := by
    have e := Cx.Hom.congr_f w (eval 1 x)
    simp at e
    simp [e, ← Cx.Hom.comm]

section
variable (a : X 0 ⟶ₖ Z) (w : a.comp (T.d 0) = 0)

@[simp] lemma aug_f_apply (x : T.tot.E i) :
    (T.aug a w).f i x = Z.reindex (by bomega) (a.f _ (eval 0 x)) := rfl

@[simp] lemma aug_ι : (T.aug a w).comp T.ι = a := by ext; simp

lemma map_aug (b : Y 0 ⟶ₖ Z') (w' : b.comp (U.d 0) = 0)
    (f : T.Hom U) (g : Z ⟶ₖ Z') (h : g.comp a = b.comp (f.app 0)) :
    g.comp (T.aug a w) = (U.aug b w').comp f.tot := by
  ext i x
  have e := Cx.Hom.congr_f h (eval 0 x)
  simp at e
  simp [e]

lemma semilinear_aug [Z.Scalar S] [∀ p, (X p).Scalar R] [T.IsLinear R] {σ : R →+* S}
    (h : a.Semilinear σ) : (T.aug a w).Semilinear σ := by
  intro i r z
  simp [h.map_smul]

lemma linear_aug [Z.Scalar R] [∀ p, (X p).Scalar R] [T.IsLinear R] (h : a.Linear R) :
    (T.aug a w).Linear R := semilinear_aug a w h.semi

end

/-! ## Fiber -/

namespace Hom

@[implicit_reducible] def fiber (f : T.Hom U) : BackTower (fun p => Cx.fiber (f.app p)) where
  d p := Cx.fiber.map _ _ (f.comm p).symm
  d_d _ := by ext <;> simp

@[simp] lemma fiber_d (f : T.Hom U) (p : ℕ) :
    f.fiber.d p = Cx.fiber.map _ _ (f.comm p).symm := rfl

open Tower.Hom (fiberAdd)

/-- Fiber commutes with totalization. -/
def totFiber (f : T.Hom U) : Cx.fiber f.tot ≅ f.fiber.tot where
  hom := {
    f _ := f.fiber.packAdd (fun p => fiberAdd
      ((eval p).comp Cx.fiber.fst)
      (sign p • (((Y p).reindex (by bomega)).comp ((eval p).comp Cx.fiber.snd)))) fun x => by
        filter_upwards [finite (Cx.fiber.fst x), finite (Cx.fiber.snd x)] with p h g
        ext <;> simp [h,g]
    comm _ _ := by
      ext <;> simp [smul_add, smul_sub]
      abel }
  inv := {
    f _ := fiberAdd
      (T.packAdd (fun p => Cx.fiber.fst.comp (eval p)) fun x => by
        filter_upwards [finite x] with p hp
        simp [hp])
      (U.packAdd
        (fun p => sign p • (((Y p).reindex (by bomega)).comp (Cx.fiber.snd.comp (eval p))))
        fun x => by
          filter_upwards [finite x] with p hp
          simp [hp])
    comm _ _ := by
      ext <;> simp [smul_add, smul_sub]
      abel }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

variable (f : T.Hom U)

@[simp] lemma eval_totFiber_hom (p : ℕ) (x : (Cx.fiber f.tot).E i) :
    eval p (f.totFiber.hom.f _ x) =
      Cx.fiber.mk (eval p (Cx.fiber.fst x))
        (sign p • (Y p).reindex (by bomega) (eval p (Cx.fiber.snd x))) := rfl

@[simp] lemma eval_fst_totFiber_inv (p : ℕ) (x : f.fiber.tot.E i) :
    eval p (Cx.fiber.fst (f.totFiber.inv.f _ x)) = Cx.fiber.fst (eval p x) := rfl

@[simp] lemma eval_snd_totFiber_inv (p : ℕ) (x : f.fiber.tot.E i) :
    eval p (Cx.fiber.snd (f.totFiber.inv.f _ x)) =
      sign p • (Y p).reindex (by bomega) (Cx.fiber.snd (eval p x)) := rfl

variable [∀ p, (X p).Scalar R] [∀ p, (Y p).Scalar R] [T.IsLinear R] [U.IsLinear R]
  [hf : ∀ p, Fact ((f.app p).Linear R)]

instance : f.fiber.IsLinear R where
  linear p := Cx.fiber.linear_map _ _ (f.comm p).symm (linear_d T p) (linear_d U p)

lemma linear_totFiber_hom [Fact (f.tot.Linear R)] : f.totFiber.hom.Linear R := by
  intro i r x
  ext p <;> simp [smul_comm (sign _)]

lemma linear_totFiber_inv [Fact (f.tot.Linear R)] : f.totFiber.inv.Linear R :=
  linear_iso_inv _ (linear_totFiber_hom _)

end Hom

/-! ## Row and column homotopies -/

/-- A row-wise homotopy by vertical cochain maps. -/
structure RowHomotopy (f g : T.Hom U) where
  s (p : ℕ) : X p ⟶ₖ Y (p+1)
  zero : (U.d 0).comp (s 0) = f.app 0 - g.app 0
  succ (p : ℕ) : (U.d (p+1)).comp (s (p+1)) =
    f.app (p+1) - g.app (p+1) - (s p).comp (T.d p)

/-- A column-wise homotopy compatible with horizontal transitions. -/
structure ColHomotopy (f g : T.Hom U) where
  app (p : ℕ) : Homotopy (f.app p) (g.app p)
  comm (p : ℕ) (i : ℤ) (x : (X (p+1)).E i) :
    (app p).s i ((T.d p).f i x) = (U.d p).f _ ((app (p+1)).s i x)

variable {f g : T.Hom U}

def ColHomotopy.tot (H : ColHomotopy f g) : Homotopy f.tot g.tot where
  s _ := U.packAdd
    (fun p => sign p • (((Y p).reindex (by bomega)).comp (((H.app p).s _).comp (eval p))))
    fun x => by
      filter_upwards [finite x] with p hp
      simp [hp]
  s_d h x := by
    ext
    simp [H.comm, Homotopy.s_d, smul_add]
    abel

@[simp] lemma ColHomotopy.eval_tot_s (H : ColHomotopy f g) (p : ℕ) (x : T.tot.E i) :
    eval p (H.tot.s _ x) =
      sign p • (Y p).reindex (by bomega) ((H.app p).s _ (eval p x)) := rfl

def RowHomotopy.tot (H : RowHomotopy f g) : Homotopy f.tot g.tot where
  s _ := U.packAdd
    (fun
    | 0 => 0
    | p+1 => ((Y (p+1)).reindex (by bomega)).comp (((H.s p).f _).comp (eval p)))
    fun x => by
      obtain ⟨b,hb⟩ := eventually_atTop.mp (finite x)
      refine eventually_atTop.mpr ⟨b+1, ?_⟩
      rintro (_|p) hp
      · omega
      · simp [hb p (by omega)]
  s_d h x := by
    ext p
    cases p with
    | zero =>
      have e := Cx.Hom.congr_f H.zero (eval 0 x)
      simp at e
      simp [e]
    | succ p =>
      have e := Cx.Hom.congr_f (H.succ p) (eval (p+1) x)
      simp at e
      simp [e, ← Cx.Hom.comm]
      abel

@[simp] lemma RowHomotopy.eval_zero_tot_s (H : RowHomotopy f g) (x : T.tot.E i) :
    eval 0 (H.tot.s _ x) = 0 := rfl
@[simp] lemma RowHomotopy.eval_succ_tot_s (H : RowHomotopy f g) (p : ℕ) (x : T.tot.E i) :
    eval (p+1) (H.tot.s _ x) =
      (Y (p+1)).reindex (by bomega) ((H.s p).f _ (eval p x)) := rfl

/-- Horizontal splitting of an augmented tower; use in conjunction with
`w : a.comp (T.d 0) = 0`. -/
structure Splitting (T : BackTower X) (a : X 0 ⟶ₖ Z) where
  r : Z ⟶ₖ X 0
  s (p : ℕ) : X p ⟶ₖ X (p+1)
  retract : a.comp r = Cx.Hom.id _
  zero : (T.d 0).comp (s 0) = Cx.Hom.id _ - r.comp a
  succ (p : ℕ) : (T.d (p+1)).comp (s (p+1)) = Cx.Hom.id _ - (s p).comp (T.d p)

/-- Tower map via augmentation of source to edge of target. -/
def edgeMap (a : X 0 ⟶ₖ Y 0) (w : a.comp (T.d 0) = 0) : T.Hom U where
  app
    | 0 => a
    | _+1 => 0
  comm
    | 0 => (Cx.Hom.comp_zero _).trans w.symm
    | _+1 => (Cx.Hom.comp_zero _).trans (Cx.Hom.zero_comp _).symm

section
variable (a : X 0 ⟶ₖ Y 0) (w : a.comp (T.d 0) = 0)

@[simp] lemma edgeMap_app_zero : (edgeMap (U := U) a w).app 0 = a := rfl
@[simp] lemma edgeMap_app_succ (p : ℕ) : (edgeMap (U := U) a w).app (p+1) = 0 := rfl

lemma tot_edgeMap : (edgeMap a w).tot = U.ι.comp (T.aug a w) := by
  ext i x p
  cases p <;> simp

end

namespace Splitting

variable {a : X 0 ⟶ₖ Z} (H : T.Splitting a) (w : a.comp (T.d 0) = 0)

def sectionTot : Z ⟶ₖ T.tot := T.ι.comp H.r

@[simp] lemma aug_sectionTot : (T.aug a w).comp H.sectionTot = Cx.Hom.id _ := by
  rw [sectionTot, ← Cx.Hom.comp_assoc, aug_ι, H.retract]

def rowHomotopy (w : a.comp (T.d 0) = 0) :
    RowHomotopy (Hom.id T) (edgeMap (H.r.comp a)
     (by rw [Cx.Hom.comp_assoc, w, Cx.Hom.comp_zero])) where
  s := H.s
  zero := H.zero
  succ p := by simpa using H.succ p

def homotopy :
    Homotopy (Cx.Hom.id _) (H.sectionTot.comp (T.aug a w)) :=
  (Homotopy.ofEq (Hom.tot_id (T := T)).symm).trans <|
    (H.rowHomotopy w).tot.trans (Homotopy.ofEq (by
      rw [tot_edgeMap, sectionTot]
      ext; simp))

@[simp] lemma eval_zero_homotopy_s (x : T.tot.E i) :
    eval 0 ((H.homotopy w).s _ x) = 0 := by simp [homotopy]

@[simp] lemma eval_succ_homotopy_s (p : ℕ) (x : T.tot.E i) :
    eval (p+1) ((H.homotopy w).s _ x) =
      (X (p+1)).reindex (by bomega) ((H.s p).f _ (eval p x)) := by
  simp [homotopy]; rfl

include H

lemma qiso_aug : (T.aug a w).Qiso := by
  intro i
  refine Function.bijective_iff_has_inverse.mpr ⟨H.sectionTot.H i, ?_, ?_⟩
  · intro x
    simpa using DFunLike.congr_fun ((H.homotopy w).H_eq i).symm x
  · intro z
    simpa [-aug_sectionTot] using Cx.Hom.congr_H (H.aug_sectionTot w) z

lemma surjective (i : ℤ) : Function.Surjective (a.f i) :=
  fun z => ⟨H.r.f _ z, Cx.Hom.congr_f H.retract z⟩

include w in
lemma exact_zero (i : ℤ) : Function.Exact ((T.d 0).f i) (a.f i) := by
  intro x
  constructor
  · intro hx
    refine ⟨(H.s 0).f _ x, ?_⟩
    simpa [hx] using Cx.Hom.congr_f H.zero x
  · rintro ⟨y,rfl⟩
    exact Cx.Hom.congr_f w y

lemma exact_succ (p : ℕ) (i : ℤ) : Function.Exact ((T.d (p+1)).f i) ((T.d p).f i) := by
  intro x
  constructor
  · intro hx
    refine ⟨(H.s (p+1)).f _ x, ?_⟩
    simpa [hx] using Cx.Hom.congr_f (H.succ p) x
  · rintro ⟨_,rfl⟩; simp

end Splitting
end BackTower
end OAI.NumberTheory.Transcendence.Cx
