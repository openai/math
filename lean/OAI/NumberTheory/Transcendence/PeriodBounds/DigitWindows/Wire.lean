module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WireLabels
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.PositivePrimitives

/-!
# Wire calculus

The scope for *Arithmetic estimates* §5.1, here for arbitrary digit prime and without
the rank bound. `S` provides the underlying ultrafilter and
normalization factor (think `1 / log k`). `C : LabelOperators S` the
label calculus; here in *wire* coordinates. Some syntactic details:

* A `Band` need not have explicit digit coordinates; it's any sequence
  of paired label and wire groups on the scale.
* For `Arr`, `push`, `pull`, explicit `C :=` may be useful.
* We write agreement (`Germ`), exactness, etc. with eventual meaning,
  so e.g. initial values don't matter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open LimitStates Filter Function
open scoped Alphabet

variable {ι : Type} [Digit]

/-- A family of wires. -/
structure Band (S : Scale ι) where
  duet : ι → PairedData
  narrowX : S.Narrow (fun i => (duet i).X)

variable {S : Scale ι}

abbrev Band.X (A : Band S) (i : ι) := (A.duet i).X
abbrev Band.W (A : Band S) (i : ι) := (A.duet i).W

instance (A : Band S) : S.Narrow A.X := A.narrowX

abbrev Val (C : LabelOperators S) (A : Band S) := C.Obj A.X

/-- A family of wire maps (the bands part of the type to aid inference). -/
structure Hom (A B : Band S) where
  of ::
  fn : ∀ i, A.W i →+ B.W i

variable {A B D : Band S}

def Hom.asPi : Hom A B ≃ (∀ i, A.W i →+ B.W i) :=
  ⟨Hom.fn, Hom.of, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (Hom A B) := Hom.asPi.addCommGroup

instance : CoeFun (Hom A B) (fun _ => ∀ i, A.W i →+ B.W i) := ⟨Hom.fn⟩

def Hom.id (A : Band S) : Hom A A := .of fun _ => .id _

def Hom.comp (g : Hom B D) (f : Hom A B) : Hom A D :=
  .of fun i => (g i).comp (f i)

def Hom.tr (f : Hom A B) (i : ι) : B.X i →+ A.X i :=
  PairedData.tr (A.duet i) (B.duet i) (f i)

variable {C : LabelOperators S}

/-- Arrow in the wire convention (the reverse direction from labels). -/
def Arr (f : Hom A B) (a : Val C A) (b : Val C B) : Prop := C.Map f.tr b a

/-- Direct image. For a quotient, the corresponding grade. -/
def push (f : Hom A B) (a : Val C A) : Val C B := C.back f.tr a

/-- Inverse image. For a subgroup, the corresponding grade. -/
def pull (f : Hom A B) (b : Val C B) : Val C A := C.forward f.tr b

def Hom.Germ (f g : Hom A B) : Prop := ∀ᶠ i in S.U, f i = g i

def Hom.Mono (f : Hom A B) : Prop := ∀ᶠ i in S.U, Function.Injective (f i)
def Hom.Epi (f : Hom A B) : Prop := ∀ᶠ i in S.U, Function.Surjective (f i)

/-- Short exact over additive groups. -/
def SES {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    (f : X →+ Y) (g : Y →+ Z) : Prop :=
  Function.Injective f ∧ Exact f g ∧ Function.Surjective g

def Short (f : Hom A B) (g : Hom B D) : Prop := ∀ᶠ i in S.U, SES (f i) (g i)

/-- A good chart on labels adapted to a pair of wire maps. -/
structure Cut (f : Hom A B) (g : Hom B D) where
  chart (i : ι) : B.X i ≃ A.X i × D.X i
  good (i : ι) : GoodChart (chart i)
  proj (i : ι) : (good i).proj = f.tr i
  incl (i : ι) : (good i).incl = g.tr i

def Band.span (A : Band S) : ℝ := S.span A.W

/-- Complementary size: the size of hot minus the size of the object. -/
def room (a : Val C A) := C.size (⊤ : Val C A) - C.size a

instance (A : Band S) : S.Narrow A.W :=
  S.narrow_of_equiv (X := A.X) fun i => (A.duet i).iso.some.toEquiv

instance (W : ι → Type) [∀ i, Alphabet (W i)] [∀ i, AddCommGroup (W i)] [S.Narrow W] :
    S.Narrow (fun i => W i →+ QZ) :=
  S.narrow_of_equiv (X := W) fun i => (finite_chars (W i)).some.symm.toEquiv

abbrev Band.ofW (S : Scale ι) (W : ι → Type)
    [∀ i, Alphabet (W i)] [∀ i, AddCommGroup (W i)] [S.Narrow W] : Band S where
  duet i := PairedData.ofW (W i)
  narrowX := inferInstance

abbrev Band.ofX (S : Scale ι) (X : ι → Type)
    [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X] : Band S where
  duet i := PairedData.ofX (X i)
  narrowX := inferInstance

abbrev Band.prod (A B : Band S) : Band S where
  duet i := (A.duet i).prod (B.duet i)
  narrowX := inferInstance

abbrev Band.pi {J : Type} [Finite J] (A : J → Band S) : Band S where
  duet i := PairedData.pi fun j => (A j).duet i
  narrowX := inferInstance

abbrev Band.sub (A : Band S) (H : ∀ i, AddSubgroup (A.W i)) : Band S :=
  ofW S fun i => H i

abbrev Band.quot (A : Band S) (H : ∀ i, AddSubgroup (A.W i)) : Band S :=
  ofW S fun i => _ ⧸ H i

def Hom.iso (e : ∀ i, A.W i ≃+ B.W i) : Hom A B :=
  .of fun i => (e i).toAddMonoidHom

section
variable (A B)
def Hom.fst : Hom (A.prod B) A := .of fun _ => .fst ..
def Hom.snd : Hom (A.prod B) B := .of fun _ => .snd ..
def Hom.inl : Hom A (A.prod B) := .of fun _ => .inl ..
def Hom.inr : Hom B (A.prod B) := .of fun _ => .inr ..
end

def Hom.coprod (f : Hom A D) (g : Hom B D) : Hom (A.prod B) D :=
  .of fun i => (f i).coprod (g i)
def Hom.prod (f : Hom D A) (g : Hom D B) : Hom D (A.prod B) :=
  .of fun i => (f i).prod (g i)

abbrev pair (a : Val C A) (b : Val C B) : Val C (A.prod B) := C.pack a b

section
variable {J : Type} [Finite J] (F : J → Band S)

def Hom.eval (j : J) : Hom (.pi F) (F j) :=
  .of fun i => Pi.evalAddMonoidHom (fun j => (F j).W i) j

def Hom.single [DecidableEq J] (j : J) : Hom (F j) (.pi F) :=
  .of fun i => AddMonoidHom.single (fun j => (F j).W i) j

variable {F}

def Hom.column (f : ∀ j, Hom A (F j)) : Hom A (.pi F) :=
  .of fun i => AddMonoidHom.pi fun j => f j i

abbrev pile (a : ∀ j, Val C (F j)) : Val C (.pi F) := C.packPi a

end

def Hom.subtype (H : ∀ i, AddSubgroup (A.W i)) : Hom (A.sub H) A :=
  .of fun i => (H i).subtype

def Hom.quotient (H : ∀ i, AddSubgroup (A.W i)) : Hom A (A.quot H) :=
  .of fun i => QuotientAddGroup.mk' (H i)

abbrev Hom.kernel (f : Hom A B) : Band S := A.sub fun i => (f i).ker
abbrev Hom.cokernel (f : Hom A B) : Band S := B.quot fun i => (f i).range

abbrev Hom.kin (f : Hom A B) : Hom f.kernel A := .subtype _
abbrev Hom.cout (f : Hom A B) : Hom B f.cokernel := .quotient _

def Hom.Isogeny (f : Hom A B) : Prop :=
  f.kernel.span = 0 ∧ f.cokernel.span = 0

namespace Hom

@[ext]
lemma ext {f g : Hom A B} (h : ∀ i, f i = g i) : f = g := asPi.injective (funext h)

@[simp]
lemma zero_at (i : ι) : (0 : Hom A B) i = 0 := rfl

@[simp]
lemma add_at (f g : Hom A B) (i : ι) : (f + g) i = f i + g i := rfl

@[simp]
lemma neg_at (f : Hom A B) (i : ι) : (-f) i = -f i := rfl

@[simp]
lemma id_at (i : ι) : id A i = .id _ := rfl

@[simp]
lemma comp_at (g : Hom B D) (f : Hom A B) (i : ι) : (g.comp f) i = (g i).comp (f i) := rfl

@[simp]
lemma fst_at (i : ι) : fst A B i = AddMonoidHom.fst .. := rfl

@[simp]
lemma snd_at (i : ι) : snd A B i = AddMonoidHom.snd .. := rfl

@[simp]
lemma inl_at (i : ι) : inl A B i = AddMonoidHom.inl .. := rfl

@[simp]
lemma inr_at (i : ι) : inr A B i = AddMonoidHom.inr .. := rfl

@[simp]
lemma prod_at (f : Hom D A) (g : Hom D B) (i : ι) :
    (f.prod g) i = (f i).prod (g i) := rfl

@[simp]
lemma coprod_at (f : Hom A D) (g : Hom B D) (i : ι) :
    (f.coprod g) i = (f i).coprod (g i) := rfl

variable {J : Type} [Finite J] {F : J → Band S}

@[simp]
lemma eval_at (j : J) (i : ι) :
    eval F j i = Pi.evalAddMonoidHom (fun j => (F j).W i) j := rfl

@[simp]
lemma single_at [DecidableEq J] (j : J) (i : ι) :
    single F j i = AddMonoidHom.single (fun j => (F j).W i) j := rfl

@[simp]
lemma column_at (f : ∀ j, Hom A (F j)) (i : ι) :
    column f i = .pi fun j => f j i := rfl

lemma tr_id : (id A).tr = fun _ => .id _ := funext fun _ => PairedData.tr_id _

lemma tr_comp (g : Hom B D) (f : Hom A B) :
    (g.comp f).tr = fun i => (f.tr i).comp (g.tr i) := funext fun _ => PairedData.tr_comp ..

lemma tr_add (f g : Hom A B) : (f + g).tr = f.tr + g.tr :=
  funext fun _ => PairedData.tr_add ..

lemma tr_zero : (0 : Hom A B).tr = 0 := funext fun _ => PairedData.tr_zero ..

lemma tr_neg (f : Hom A B) : (-f).tr = -f.tr := funext fun _ => PairedData.tr_neg ..

lemma tr_fst : (fst A B).tr = fun _ => .inl .. := funext fun _ => PairedData.tr_fst ..

lemma tr_snd : (snd A B).tr = fun _ => .inr .. := funext fun _ => PairedData.tr_snd ..

lemma tr_inl : (inl A B).tr = fun _ => .fst .. := funext fun _ => PairedData.tr_inl ..

lemma tr_inr : (inr A B).tr = fun _ => .snd .. := funext fun _ => PairedData.tr_inr ..

lemma tr_prod (f : Hom D A) (g : Hom D B) :
    (f.prod g).tr = fun i => (f.tr i).coprod (g.tr i) := by
  funext i
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_prod, AddMonoidHom.coprod_apply, map_add, AddMonoidHom.add_apply]
  exact congrArg₂ (· + ·) (PairedData.tr_char ..) (PairedData.tr_char ..)

lemma tr_coprod (f : Hom A D) (g : Hom B D) :
    (f.coprod g).tr = fun i => (f.tr i).prod (g.tr i) := by
  funext i
  refine (PairedData.tr_eq_iff ..).mpr fun x w => ?_
  rw [PairedData.char_prod, coprod_at, AddMonoidHom.coprod_apply, map_add]
  exact congrArg₂ (· + ·) (PairedData.tr_char ..) (PairedData.tr_char ..)

lemma tr_eval [DecidableEq J] (j : J) :
    (eval F j).tr = fun i => AddMonoidHom.single (fun j => (F j).X i) j :=
  funext fun _ => PairedData.tr_eval ..

lemma tr_single [DecidableEq J] (j : J) :
    (single F j).tr = fun i => Pi.evalAddMonoidHom (fun j => (F j).X i) j :=
  funext fun _ => PairedData.tr_single ..

/-- Get a wire map with specified transpose. -/
def ofLabel (g : ∀ i, B.X i →+ A.X i) : Hom A B :=
  .of fun i => (PairedData.trEquiv ..).symm (g i)

lemma tr_ofLabel (g : ∀ i, B.X i →+ A.X i) : tr (A := A) (B := B) (ofLabel g) = g :=
  funext fun _ => (PairedData.trEquiv ..).apply_symm_apply _

lemma injective_tr (f : Hom A B) (i : ι) : Injective (f.tr i) ↔ Surjective (f i) :=
  PairedData.injective_tr ..

lemma surjective_tr (f : Hom A B) (i : ι) : Surjective (f.tr i) ↔ Injective (f i) :=
  PairedData.surjective_tr ..

lemma Mono.tr {f : Hom A B} (h : f.Mono) : ∀ᶠ i in S.U, Surjective (f.tr i) :=
  h.mono fun _ => (surjective_tr ..).mpr

lemma Epi.tr {f : Hom A B} (h : f.Epi) : ∀ᶠ i in S.U, Injective (f.tr i) :=
  h.mono fun _ => (injective_tr ..).mpr

end Hom
end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
