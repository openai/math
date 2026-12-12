module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
import Mathlib.Tactic.Abel

/-!
# Horizontal towers and product totalization

`Tower X`: horizontal differential on `X : ℕ → Cx`.
`T.tot`: product total with differential `d_horiz + sign p * d_vert`.
* `X p`, `T.d p`: columns and horizontal differential
* `Tower.eval p`: component at p (vertical degree i-p)
* `Tower.Hom.tot` functoriality; scalar with `[∀ p, (X p).Scalar R] [T.IsLinear R]`
* `T.π` edge projection, `T.aug` from augmentation of row

See `TowerExact` for vanishing, edge sequences, quasi-isomorphisms.
-/

@[expose] public section
noncomputable section

universe u v w

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

lemma Hom.congr_f {X : Cx} {Y : Cx} {f g : X ⟶ₖ Y} (h : f = g) {i : ℤ} (x : X.E i) :
    f.f i x = g.f i x := by rw [h]
lemma Hom.congr_H {X : Cx} {Y : Cx} {f g : X ⟶ₖ Y} (h : f = g) {i : ℤ} (x : X.H i) :
    f.H i x = g.H i x := by rw [h]

/-- A complex of complexes, in nonnegative horizontal degrees. -/
structure Tower (X : ℕ → Cx.{u}) where
  d (p : ℕ) : X p ⟶ₖ X (p+1)
  d_d (p : ℕ) : (d (p+1)).comp (d p) = 0

attribute [simp] Tower.d_d

namespace Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}} {Z₁ : ℕ → Cx.{w}}
  {T : Tower X} {U : Tower Y} {V : Tower Z₁}
  {i j k : ℤ} {p q : ℕ} {R S : Type*} [Ring R] [Ring S]

@[simp] lemma d_d_f (T : Tower X) (p : ℕ) (x : (X p).E i) :
    (T.d (p+1)).f i ((T.d p).f i x) = 0 := Hom.congr_f (T.d_d p) x

@[simp] lemma d_d_H (T : Tower X) (p : ℕ) (x : (X p).H i) :
    (T.d (p+1)).H i ((T.d p).H i x) = 0 := by simpa [-d_d] using Hom.congr_H (T.d_d p) x

structure Hom (T : Tower X) (U : Tower Y) where
  app (p : ℕ) : X p ⟶ₖ Y p
  comm (p : ℕ) : (U.d p).comp (app p) = (app (p+1)).comp (T.d p)

class IsLinear (T : Tower X) (R : Type*) [Ring R] [∀ p, (X p).Scalar R] : Prop where
  linear (p : ℕ) : (T.d p).Linear R

@[simp] lemma linear_d (T : Tower X) [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) : (T.d p).Linear R :=
  IsLinear.linear p

@[simp] lemma d_f_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).E i) :
    (T.d p).f i (r • x) = r • (T.d p).f i x := linear_d ..

@[simp] lemma d_H_smul [∀ p, (X p).Scalar R] [T.IsLinear R] (p : ℕ) (r : R) (x : (X p).H i) :
    (T.d p).H i (r • x) = r • (T.d p).H i x := (linear_d T p).H_smul ..

attribute [local instance] Cx.scalarInt in
lemma linear_int (T : Tower X) : T.IsLinear ℤ where
  linear _ := Cx.Hom.linear_int _

namespace Hom

@[simp] lemma comm_f (f : T.Hom U) (p : ℕ) (x : (X p).E i) :
    (U.d p).f i ((f.app p).f i x) = (f.app (p+1)).f i ((T.d p).f i x) :=
  Cx.Hom.congr_f (f.comm p) x

@[simp] lemma comm_H (f : T.Hom U) (p : ℕ) (x : (X p).H i) :
    (U.d p).H i ((f.app p).H i x) = (f.app (p+1)).H i ((T.d p).H i x) := by
  simpa using Cx.Hom.congr_H (f.comm p) x

lemma app_injective : Function.Injective (app : Hom T U → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext]
lemma ext {α β : Hom T U} (h : ∀ a, α.app a = β.app a) : α = β :=
  app_injective (funext h)

def id (T : Tower X) : Hom T T where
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
lemma comp_assoc {A : ℕ → Cx} {W : Tower A} (γ : Hom V W) (β : Hom U V) (α : Hom T U) :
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

/-- Vertical degree. Kept as `vdeg` to shield the dependent occurrences
from definitional simplification (cast through addition). -/
abbrev vdeg (i : ℤ) (p : ℕ) : ℤ := i - p

/-- Solve vertical degree equations. Open `OAI.NumberTheory.Transcendence.Cx.Tower` to use. -/
scoped macro "vomega" : tactic =>
  `(tactic| ((try dsimp only [vdeg] at *); omega))

abbrev Entries (_ : Tower X) (i : ℤ) := ∀ p : ℕ, (X p).E (vdeg i p)

def horAux (T : Tower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  AddMonoidHom.pi fun
    | 0 => 0
    | p+1 => ((X (p+1)).reindex (by vomega)).comp <|
        ((T.d p).f _).comp (Pi.evalAddMonoidHom _ p)

def verAux (T : Tower X) (h : i+1=j) : T.Entries i →+ T.Entries j :=
  AddMonoidHom.pi fun p => sign p • (((X p).d (by vomega)).comp (Pi.evalAddMonoidHom _ p))

@[simp] lemma horAux_zero (h : i+1=j) (x : T.Entries i) : T.horAux h x 0 = 0 := rfl
@[simp] lemma horAux_succ (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.horAux h x (p+1) = (X (p+1)).reindex (by vomega) ((T.d p).f _ (x p)) := rfl
@[simp] lemma verAux_apply (h : i+1=j) (x : T.Entries i) (p : ℕ) :
    T.verAux h x p = sign p • (X p).d (by vomega) (x p) := rfl

/-- Product total, differential `d_h + sign p • d_v`. -/
@[implicit_reducible] def tot (T : Tower X) : Cx where
  E i := .of (T.Entries i)
  d h := T.horAux h + T.verAux h
  d_d {i j k} h g x := by
    change (T.horAux g + T.verAux g) ((T.horAux h + T.verAux h) x) = 0
    funext p
    match p with
    | 0 => simp
    | 1 => simp [← Cx.Hom.comm]
    | p+1+1 => simp [← Cx.Hom.comm]

def eval (p : ℕ) : T.tot.E i →+ (X p).E (vdeg i p) := Pi.evalAddMonoidHom _ p
def pack (T : Tower X) (x : T.Entries i) : T.tot.E i := x

@[simp] lemma eval_pack (x : T.Entries i) (p : ℕ) : eval p (T.pack x) = x p := rfl
@[simp] lemma pack_eval (x : T.tot.E i) : T.pack (fun p => eval p x) = x := rfl

@[ext] lemma tot_ext {x y : T.tot.E i} (h : ∀ p, eval p x = eval p y) : x = y :=
  funext h

@[simp] lemma eval_reindex (p : ℕ) (h : i=j) (x : T.tot.E i) :
    eval p (T.tot.reindex h x) = (X p).reindex (by vomega) (eval p x) := by subst j; rfl

/-- Horizontal part. -/
def hor (T : Tower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.horAux h
/-- Vertical part (signed). -/
def ver (T : Tower X) (h : i+1=j) : T.tot.E i →+ T.tot.E j := T.verAux h

@[simp] lemma eval_zero_hor (h : i+1=j) (x : T.tot.E i) : eval 0 (T.hor h x) = 0 := rfl
@[simp] lemma eval_succ_hor (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval (p+1) (T.hor h x) =
      (X (p+1)).reindex (by vomega) ((T.d p).f _ (eval p x)) := rfl
@[simp] lemma eval_ver (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval p (T.ver h x) = sign p • (X p).d (by vomega) (eval p x) := rfl

lemma tot_d (T : Tower X) (h : i+1=j) :
    T.tot.d h = T.hor h + T.ver h := rfl

@[simp] lemma eval_zero_d (h : i+1=j) (x : T.tot.E i) :
    eval 0 (T.tot.d h x) = (X 0).d (by vomega) (eval 0 x) := by simp [tot_d]

@[simp] lemma eval_succ_d (p : ℕ) (h : i+1=j) (x : T.tot.E i) :
    eval (p+1) (T.tot.d h x) =
      (X (p+1)).reindex (by vomega) ((T.d p).f _ (eval p x)) -
        sign p • (X (p+1)).d (by vomega) (eval (p+1) x) := by
  simp [tot_d, sub_eq_add_neg]

/-- Include one entry. -/
def entry (T : Tower X) (p : ℕ) (h : j = vdeg i p) : (X p).E j →+ T.tot.E i :=
  (AddMonoidHom.single _ p).comp ((X p).reindex h)

@[simp] lemma eval_entry (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    eval p (T.entry p h x) = (X p).reindex h x := Pi.single_eq_same ..

@[simp] lemma eval_entry_ne (hne : q ≠ p) (h : j = vdeg i p) (x : (X p).E j) :
    eval q (T.entry p h x) = 0 := Pi.single_eq_of_ne hne _

lemma d_entry (g : i+1=k) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    T.tot.d g (T.entry p h x) =
      T.entry (p+1) (by vomega) ((T.d p).f _ x) +
        sign p • T.entry p rfl ((X p).d (by vomega) x) := by
  ext q
  simp only [tot_d, AddMonoidHom.add_apply, map_add, eval_ver, map_zsmul]
  congr 1
  · cases q with
    | zero => simp
    | succ q => obtain rfl|hne := eq_or_ne q p <;> simp [*]
  · obtain rfl|hne := eq_or_ne q p <;> simp [*]

lemma surjective_eval (T : Tower X) (p : ℕ) (i : ℤ) :
    Function.Surjective (eval (T := T) (i := i) p) :=
  fun x => ⟨T.entry p rfl x, by simp⟩

lemma subsingleton_tot (h : ∀ p, Subsingleton ((X p).E (vdeg i p))) :
    Subsingleton (T.tot.E i) :=
  ⟨fun _ _ => tot_ext (fun _ => Subsingleton.elim _ _)⟩

lemma isGE_tot {b : ℤ} (h : ∀ p, (X p).IsGE b) : T.tot.IsGE b :=
  fun _ _ => subsingleton_tot (fun p => h p _ (by vomega))

section
variable [∀ p, (X p).Scalar R] [T.IsLinear R]

instance scalarTot : T.tot.Scalar R where
  inst i := (inferInstance : Module R (T.Entries i))
  d_smul {i j} h r x := by
    let : ∀ n, Module R (T.tot.E n) := fun n => (inferInstance : Module R (T.Entries n))
    have step (n : ℤ) (p : ℕ) (y : T.tot.E n) : eval p (r • y) = r • eval p y := rfl
    ext p
    cases p
    · rw [eval_zero_d, step, step, eval_zero_d, d_smul]
    · rw [eval_succ_d, step, step, step, eval_succ_d, d_f_smul, reindex_smul,
        d_smul, smul_comm (sign _), smul_sub]

@[simp] lemma eval_smul (p : ℕ) (r : R) (x : T.tot.E i) :
    eval p (r • x) = r • eval p x := rfl

@[simp] lemma entry_smul (p : ℕ) (h : j = vdeg i p) (r : R) (x : (X p).E j) :
    T.entry p h (r • x) = r • T.entry p h x := by
  ext q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

end

instance smulCommTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S]
    [∀ p, SMulCommClass R S ((X p).E (vdeg i p))] :
    SMulCommClass R S (T.tot.E i) := (inferInstance : SMulCommClass R S (T.Entries i))

instance isScalarTowerTot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (X p).Scalar S] [T.IsLinear S] [SMul R S]
    [∀ p, IsScalarTower R S ((X p).E (vdeg i p))] :
    IsScalarTower R S (T.tot.E i) := (inferInstance : IsScalarTower R S (T.Entries i))

/-! ## Mapping -/

def packAdd (T : Tower X) {A : Type*} [AddCommGroup A] (f : ∀ p, A →+ (X p).E (vdeg i p)) :
    A →+ T.tot.E i := AddMonoidHom.pi f

@[simp] lemma eval_packAdd {A : Type*} [AddCommGroup A] (p : ℕ)
    (f : ∀ p, A →+ (X p).E (vdeg i p)) (a : A) :
    eval p (T.packAdd f a) = f p a := rfl

namespace Hom

def tot (f : T.Hom U) : T.tot ⟶ₖ U.tot where
  f _ := U.packAdd fun p => ((f.app p).f _).comp (eval p)
  comm _ _ := by ext p; cases p <;> simp

@[simp] lemma eval_tot (p : ℕ) (f : T.Hom U) (x : T.tot.E i) :
    eval p (f.tot.f _ x) = (f.app p).f _ (eval p x) := rfl

lemma tot_entry (f : T.Hom U) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    f.tot.f _ (T.entry p h x) = U.entry p h ((f.app p).f _ x) := by
  ext q
  obtain rfl|hne := eq_or_ne q p <;> simp [*]

@[simp] lemma tot_id : (id T).tot = Cx.Hom.id _ := rfl
@[simp] lemma tot_comp (g : U.Hom V) (f : T.Hom U) :
    (g.comp f).tot = g.tot.comp f.tot := rfl
@[simp] lemma tot_zero : (0 : T.Hom U).tot = 0 := rfl
@[simp] lemma tot_add (f g : T.Hom U) : (f+g).tot = f.tot + g.tot := rfl
@[simp] lemma tot_sub (f g : T.Hom U) : (f-g).tot = f.tot - g.tot := rfl
@[simp] lemma tot_neg (f : T.Hom U) : (-f).tot = -f.tot := rfl

lemma Semilinear.tot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Y p).Scalar S] [U.IsLinear S]
    {σ : R →+* S} {f : T.Hom U} (h : f.Semilinear σ) : f.tot.Semilinear σ :=
  fun _ _ _ => tot_ext fun _ => h ..

lemma Linear.tot [∀ p, (X p).Scalar R] [T.IsLinear R] [∀ p, (Y p).Scalar R] [U.IsLinear R]
    {f : T.Hom U} (h : f.Linear R) : f.tot.Linear R :=
  fun _ _ _ => tot_ext fun _ => h ..

lemma injective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Injective ((f.app p).f (vdeg i p))) :
    Function.Injective (f.tot.f i) := fun _ _ e =>
  tot_ext fun p => h p (congrArg (eval p) e)

lemma surjective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Surjective ((f.app p).f (vdeg i p))) :
    Function.Surjective (f.tot.f i) := by
  intro y
  choose x hx using fun p => h p (eval p y)
  exact ⟨T.pack x, tot_ext hx⟩

lemma bijective_tot (f : T.Hom U) (i : ℤ)
    (h : ∀ p, Function.Bijective ((f.app p).f (vdeg i p))) :
    Function.Bijective (f.tot.f i) :=
  ⟨f.injective_tot i (fun p => (h p).1), f.surjective_tot i (fun p => (h p).2)⟩

lemma exact_tot (f : T.Hom U) (g : U.Hom V) (i : ℤ)
    (h : ∀ p, Function.Exact ((f.app p).f (vdeg i p)) ((g.app p).f (vdeg i p))) :
    Function.Exact (f.tot.f i) (g.tot.f i) := by
  intro y
  constructor
  · intro e
    have a p := (h p (eval p y)).mp (congrArg (eval p) e)
    choose x hx using a
    exact ⟨T.pack x, tot_ext hx⟩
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

def π (T : Tower X) : T.tot ⟶ₖ X 0 where
  f _ := ((X 0).reindex (by vomega)).comp (eval 0)
  comm _ _ := by simp

@[simp] lemma π_f_apply (x : T.tot.E i) :
    T.π.f i x = (X 0).reindex (by vomega) (eval 0 x) := rfl

@[simp] lemma π_tot (f : T.Hom U) : U.π.comp f.tot = (f.app 0).comp T.π := by ext; simp

@[simp] lemma linear_π [∀ p, (X p).Scalar R] [T.IsLinear R] : T.π.Linear R := by intro i r x; simp

def πHomotopy (T : Tower X) : Homotopy ((T.d 0).comp T.π) 0 where
  s _ := ((X 1).reindex (by vomega)).comp (eval 1)
  s_d _ _ := by simp

@[simp] lemma d_π_H (x : T.tot.H i) : (T.d 0).H i (T.π.H i x) = 0 := by
  simpa using DFunLike.congr_fun (T.πHomotopy.H_eq i) x

variable {Z : Cx} {Z' : Cx}

def aug (T : Tower X) (a : Z ⟶ₖ X 0) (w : (T.d 0).comp a = 0) : Z ⟶ₖ T.tot where
  f _ := (T.entry 0 (by vomega)).comp (a.f _)
  comm h z := by
    have e : (T.d 0).f _ (a.f _ z) = 0 := Cx.Hom.congr_f w z
    simp [d_entry, e, ← Cx.Hom.comm]
    ext p
    obtain rfl|hne := eq_or_ne p 0 <;> simp [*, -Cx.Hom.comm]

section
variable (a : Z ⟶ₖ X 0) (w : (T.d 0).comp a = 0)

@[simp] lemma aug_f_apply (z : Z.E i) :
    (T.aug a w).f i z = T.entry 0 (by vomega) (a.f i z) := rfl

@[simp] lemma π_aug : T.π.comp (T.aug a w) = a := by ext; simp

lemma map_aug (b : Z' ⟶ₖ Y 0) (w' : (U.d 0).comp b = 0)
    (f : T.Hom U) (g : Z ⟶ₖ Z') (h : b.comp g = (f.app 0).comp a) :
    (U.aug b w').comp g = f.tot.comp (T.aug a w) := by
  apply Cx.Hom.ext
  intro i z
  have e : b.f _ (g.f _ z) = (f.app 0).f _ (a.f _ z) := Cx.Hom.congr_f h z
  simp [f.tot_entry, e]

lemma semilinear_aug [Z.Scalar R] [∀ p, (X p).Scalar S] [T.IsLinear S] {σ : R →+* S}
    (h : a.Semilinear σ) : (T.aug a w).Semilinear σ := by
  intro i r z
  simp [h.map_smul]

lemma linear_aug [Z.Scalar R] [∀ p, (X p).Scalar R] [T.IsLinear R] (h : a.Linear R) :
    (T.aug a w).Linear R := semilinear_aug a w h.semi

end

/-! ## Fiber -/

namespace Hom

@[implicit_reducible] def fiber (f : T.Hom U) : Tower (fun p => Cx.fiber (f.app p)) where
  d p := Cx.fiber.map _ _ (f.comm p).symm
  d_d _ := by ext <;> simp

@[simp] lemma fiber_d (f : T.Hom U) (p : ℕ) :
    f.fiber.d p = Cx.fiber.map _ _ (f.comm p).symm := rfl

def fiberAdd {A : Cx} {B : Cx} {f : A ⟶ₖ B} {G : Type*} [AddCommGroup G]
    (a : G →+ A.E i) (b : G →+ B.E (i-1)) : G →+ (Cx.fiber f).E i := a.prod b

@[simp] lemma fiberAdd_apply {A : Cx} {B : Cx} {f : A ⟶ₖ B} {G : Type*} [AddCommGroup G]
    (a : G →+ A.E i) (b : G →+ B.E (i-1)) (x : G) :
    fiberAdd (f := f) a b x = Cx.fiber.mk (a x) (b x) := rfl

/-- Fiber commutes with totalization. -/
def totFiber (f : T.Hom U) : Cx.fiber f.tot ≅ f.fiber.tot where
  hom := {
    f _ := f.fiber.packAdd fun p => fiberAdd
      ((eval p).comp Cx.fiber.fst)
      (sign p • (((Y p).reindex (by vomega)).comp ((eval p).comp Cx.fiber.snd)))
    comm _ _ := by
      ext p <;> cases p <;> simp [smul_sub]
      abel }
  inv := {
    f _ := fiberAdd
      (T.packAdd fun p => Cx.fiber.fst.comp (eval p))
      (U.packAdd fun p => sign p • (((Y p).reindex (by vomega)).comp (Cx.fiber.snd.comp (eval p))))
    comm _ _ := by
      ext p <;> cases p <;> simp [smul_sub]
      abel }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

variable (f : T.Hom U)

@[simp] lemma eval_totFiber_hom (p : ℕ) (x : (Cx.fiber f.tot).E i) :
    eval p (f.totFiber.hom.f _ x) =
      Cx.fiber.mk (eval p (Cx.fiber.fst x))
        (sign p • (Y p).reindex (by vomega) (eval p (Cx.fiber.snd x))) := rfl

@[simp] lemma eval_fst_totFiber_inv (p : ℕ) (x : f.fiber.tot.E i) :
    eval p (Cx.fiber.fst (f.totFiber.inv.f _ x)) = Cx.fiber.fst (eval p x) := rfl

@[simp] lemma eval_snd_totFiber_inv (p : ℕ) (x : f.fiber.tot.E i) :
    eval p (Cx.fiber.snd (f.totFiber.inv.f _ x)) =
      sign p • (Y p).reindex (by vomega) (Cx.fiber.snd (eval p x)) := rfl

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
end Tower
end OAI.NumberTheory.Transcendence.Cx
