module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.FreeAbelianGroup
public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing

/-!
# Cell complexes

Here a `Cell C` is a formal finite complex of objects of a category
`C`. These formal complexes are our basic objects for many constructions:
* Cohomology (of varieties, pairs, etc.) and period comparisons by
  means of diagram-level zigzags;
* The category of geometric motives, essentially a localization on
  these formal complexes.

Concretely this is a strictly finite complex in the additive envelope of
`C`. For ease of use we keep a single index type and a degree function;
Mathlib's `Mat_` or similar constructions degree-by-degree tend to introduce
dependent types. Also this permits finite data (algorithmic use).

Grading convention: `deg` is the **chain** degree, so that a single
`X` in degree one corresponds in cohomological conventions to
the complex concentrated in degree −1, or `X[1]`. Consequently in
**cochains** `A.coh P`, the total (cohomological) degree is
`A.deg i + (internal degree)`. Total differential convention:
horizontal = cell direction (pull back by matrix entries),
vertical sign `(-1)^(A.deg i)`.

API:
* Notation `X ⟶ℤ Y` = `FreeAbelianGroup (X ⟶ Y)`, generators
  `FreeAbelianGroup.of`; `ZArrow.comp` for composition. No
  preadditive structure on `C` needed.
* `Cell C` is a preadditive category. Objects `A : Cell C`, matrix
  maps `f : A ⟶ B`; entries `f.f i j : A.X i ⟶ℤ B.X j`.
  `Cell.comp_f` expands a composite.
* `A.coh P` is a `Cx` for a presheaf complex `P : Cᵒᵖ ⥤ Cx`;
  use syntax `x : (A.coh P).E n` for cochains consistently
  (rather than definitionally equal `A.Cochain P n` syntax).
  Term `x.val i q` in degree `q` of `P(A.X i)`, zero unless
  `A.deg i + q = n` (`x.supp i q h`). Expand the differential
  with `Cell.val_d` (auto (q-1)) or `Cell.val_d'`.
* `Cell.pull P f : B.coh P ⟶ A.coh P`; `Cell.val_pull` to expand.

Tip: spell out the universes of `Cx` explicitly while proving
theorems if `simp` unexpectedly doesn't simplify, due to universe
metavariables.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Transcendence

universe v u w
variable {C : Type u} [Category.{v} C]

/-- Formal integral sums of arrows. -/
scoped notation:10 X:10 " ⟶ℤ " Y:11 => FreeAbelianGroup (X ⟶ Y)

namespace ZArrow

open FreeAbelianGroup

variable {W X Y Z : C}

/-- Composition, bundled. -/
def compAdd : (X ⟶ℤ Y) →+ (Y ⟶ℤ Z) →+ (X ⟶ℤ Z) :=
  lift (fun f => map (fun g => f ≫ g))

/-- Composition. -/
def comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) : X ⟶ℤ Z :=
  compAdd f g

@[simp] lemma of_comp_of (f : X ⟶ Y) (g : Y ⟶ Z) :
    comp (of f) (of g) = of (f ≫ g) := by simp [comp, compAdd, map_of_apply]

@[simp] lemma zero_comp (g : Y ⟶ℤ Z) :
    comp (0 : X ⟶ℤ Y) g = 0 := map_zero (compAdd.flip g)

@[simp] lemma comp_zero (g : X ⟶ℤ Y) :
    comp g (0 : Y ⟶ℤ Z) = 0 := map_zero (compAdd g)

@[simp] lemma add_comp (f f' : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (f + f') g = comp f g + comp f' g :=
  map_add (compAdd.flip g) f f'

@[simp] lemma sub_comp (f f' : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (f - f') g = comp f g - comp f' g :=
  map_sub (compAdd.flip g) f f'

@[simp] lemma neg_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (-f) g = -comp f g :=
  map_neg (compAdd.flip g) f

@[simp] lemma nsmul_comp (n : ℕ) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (n • f) g = n • comp f g :=
  map_nsmul (compAdd.flip g) n f

@[simp] lemma zsmul_comp (n : ℤ) (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    comp (n • f) g = n • comp f g :=
  map_zsmul (compAdd.flip g) n f

lemma sum_comp {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y)) (g : Y ⟶ℤ Z) :
    comp (∑ i ∈ s, f i) g = ∑ i ∈ s, comp (f i) g :=
  map_sum (compAdd.flip g) f s

@[simp] lemma comp_add (g : X ⟶ℤ Y) (f f' : Y ⟶ℤ Z) :
    comp g (f + f') = comp g f + comp g f' :=
  map_add (compAdd g) f f'

@[simp] lemma comp_sub (g : X ⟶ℤ Y) (f f' : Y ⟶ℤ Z) :
    comp g (f - f') = comp g f - comp g f' :=
  map_sub (compAdd g) f f'

@[simp] lemma comp_neg (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (-f) = -comp g f :=
  map_neg (compAdd g) f

@[simp] lemma comp_nsmul (n : ℕ) (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (n • f) = n • comp g f :=
  map_nsmul (compAdd g) n f

@[simp] lemma comp_zsmul (n : ℤ) (g : X ⟶ℤ Y) (f : Y ⟶ℤ Z) :
    comp g (n • f) = n • comp g f :=
  map_zsmul (compAdd g) n f

lemma comp_sum {ι : Type*} (s : Finset ι) (g : X ⟶ℤ Y) (f : ι → (Y ⟶ℤ Z)) :
    comp g (∑ i ∈ s, f i) = ∑ i ∈ s, comp g (f i) :=
  map_sum (compAdd g) f s

@[simp] lemma id_comp (f : X ⟶ℤ Y) : comp (of (𝟙 X)) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_id (f : X ⟶ℤ Y) : comp f (of (𝟙 Y)) = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma assoc (f : W ⟶ℤ X) (g : X ⟶ℤ Y) (h : Y ⟶ℤ Z) :
    comp (comp f g) h = comp f (comp g h) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> try solve | simp [-of_comp_of, *]
  rw [of_comp_of]
  induction h using FreeAbelianGroup.induction_on <;> simp_all

lemma massoc {ι κ : Type*} [Fintype ι] [Fintype κ] {X : ι → C} {Y : κ → C}
    (f : ∀ i, W ⟶ℤ X i) (g : ∀ i j, X i ⟶ℤ Y j) (h : ∀ j, Y j ⟶ℤ Z) :
    ∑ j, comp (∑ i, comp (f i) (g i j)) (h j) =
      ∑ i, comp (f i) (∑ j, comp (g i j) (h j)) := by
  simp only [sum_comp, comp_sum, assoc]
  rw [Finset.sum_comm]

section diag
variable {ι : Type*} (X : ι → C)
open scoped Classical in
/-- Kronecker delta. -/
def delta (i j : ι) : X i ⟶ℤ X j :=
  if h : i = j then of (eqToHom (congrArg X h)) else 0

@[simp] lemma delta_self (i : ι) : delta X i i = of (𝟙 (X i)) := by simp [delta]

@[simp] lemma delta_of_ne {i j : ι} (h : i ≠ j) : delta X i j = 0 := by simp [delta, h]

variable [Fintype ι]

@[simp] lemma delta_comp (f : ∀ i, X i ⟶ℤ Y) (i : ι) :
    ∑ j, comp (delta X i j) (f j) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

@[simp] lemma comp_delta (f : ∀ i, W ⟶ℤ X i) (i : ι) :
    ∑ j, comp (f j) (delta X j i) = f i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h])]
  simp

end diag
end ZArrow
open ZArrow

/-- A finite formal complex. -/
structure Cell (C : Type u) [Category.{v} C] where
  ι : Type
  [fintype : Fintype ι]
  deg : ι → ℤ
  X : ι → C
  d (i j : ι) : X i ⟶ℤ X j
  d_deg (i j : ι) : deg i ≠ deg j + 1 → d i j = 0
  dd (i k : ι) : ∑ j, comp (d i j) (d j k) = 0

namespace Cell

attribute [instance] fintype
attribute [simp] dd

variable {A B D : Cell C}

structure Hom (A B : Cell C) where
  f (i : A.ι) (j : B.ι) : A.X i ⟶ℤ B.X j
  f_deg (i j) : A.deg i ≠ B.deg j → f i j = 0
  comm (i k) : ∑ j, comp (f i j) (B.d j k) = ∑ j, comp (A.d i j) (f j k)

lemma Hom.f_injective : Function.Injective (f : Hom A B → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

instance : Category.{v} (Cell C) where
  Hom := Hom
  id A :=
    { f := delta A.X
      f_deg := fun _ _ h => delta_of_ne _ (ne_of_apply_ne _ h)
      comm := by intros; rw [delta_comp, comp_delta] }
  comp {A B D} f g :=
    { f := fun i k => ∑ j, comp (f.f i j) (g.f j k)
      f_deg := by
        intro i k h
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases h' : A.deg i = B.deg j
        · rw [h'] at h
          simp [g.f_deg _ _ h]
        · simp [f.f_deg _ _ h']
      comm := by
        intro i k
        rw [massoc]
        simp_rw [g.comm]
        rw [← massoc]
        simp_rw [f.comm]
        rw [massoc] }
  id_comp f := Hom.f_injective <| funext fun _ => funext fun _ => delta_comp ..
  comp_id f := Hom.f_injective <| funext fun _ => funext fun _ => comp_delta ..
  assoc _ _ _ := Hom.f_injective <| funext fun _ => funext fun _ => massoc ..

@[ext] lemma Hom.ext {f g : A ⟶ B} (h : ∀ i j, f.f i j = g.f i j) : f = g :=
  Hom.f_injective (funext fun i => funext (h i))

@[simp] lemma id_f (i j : A.ι) : (𝟙 A : A ⟶ A).f i j = delta A.X i j := rfl

lemma comp_f (f : A ⟶ B) (g : B ⟶ D) (i k) :
    (f ≫ g).f i k = ∑ j, comp (f.f i j) (g.f j k) := rfl

-- Additive operations as local instances until bundled into Preadditive.
section
local instance : Zero (A ⟶ B) := ⟨⟨0, fun _ _ _ => rfl, by simp⟩⟩
local instance : Add (A ⟶ B) := ⟨fun f g => ⟨f.f + g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_add_distrib, f.comm, g.comm]⟩⟩
local instance : Sub (A ⟶ B) := ⟨fun f g => ⟨f.f - g.f,
  fun i j h => by simp [f.f_deg i j h, g.f_deg i j h],
  by simp [Finset.sum_sub_distrib, f.comm, g.comm]⟩⟩
local instance : Neg (A ⟶ B) := ⟨fun f => ⟨-f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [f.comm]⟩⟩
local instance : SMul ℕ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩
local instance : SMul ℤ (A ⟶ B) := ⟨fun n f => ⟨n • f.f,
  fun i j h => by simp [f.f_deg i j h], by simp [← Finset.smul_sum, f.comm]⟩⟩

instance : Preadditive (Cell C) where
  homGroup A B := Function.Injective.addCommGroup (Hom.f : (A ⟶ B) → _) Hom.f_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)
  add_comp A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j + g.f i j) (h.f j k) = _ from
    (by simp only [ZArrow.add_comp, Finset.sum_add_distrib]; rfl)
  comp_add A B D f g h := Hom.ext fun i k =>
    show ∑ j, comp (f.f i j) (g.f j k + h.f j k) = _ from
    (by simp only [ZArrow.comp_add, Finset.sum_add_distrib]; rfl)
end

@[simp] lemma zero_f (i j) : (0 : A ⟶ B).f i j = 0 := rfl
@[simp] lemma add_f (f g : A ⟶ B) (i j) : (f + g).f i j = f.f i j + g.f i j := rfl
@[simp] lemma sub_f (f g : A ⟶ B) (i j) : (f - g).f i j = f.f i j - g.f i j := rfl
@[simp] lemma neg_f (f : A ⟶ B) (i j) : (-f).f i j = -f.f i j := rfl
@[simp] lemma nsmul_f (n : ℕ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl
@[simp] lemma zsmul_f (n : ℤ) (f : A ⟶ B) (i j) : (n • f).f i j = n • f.f i j := rfl

def entry (i : A.ι) (j : B.ι) : (A ⟶ B) →+ (A.X i ⟶ℤ B.X j) where
  toFun f := f.f i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma entry_apply (i : A.ι) (j : B.ι) (f : A ⟶ B) : entry i j f = f.f i j := rfl

@[simp] lemma sum_f {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) (i j) :
    (∑ a ∈ s, f a).f i j = ∑ a ∈ s, (f a).f i j := map_sum (entry i j) f s

end Cell
open Opposite

namespace ZArrow
open FreeAbelianGroup

-- Evaluation of formal arrows on contravariant cochains
variable (P : Cᵒᵖ ⥤ Cx) {X Y Z : C}

def act : (X ⟶ℤ Y) →+ (P.obj (op Y) ⟶ P.obj (op X)) :=
  lift (fun f => P.map f.op)

@[simp] lemma act_of (f : X ⟶ Y) : act P (of f) = P.map f.op :=
  lift_apply_of _ _

@[simp] lemma act_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    act P (comp f g) = act P g ≫ act P f := by
  induction f using FreeAbelianGroup.induction_on <;> try solve
    | simp [*, Preadditive.comp_add]
  induction g using FreeAbelianGroup.induction_on <;> simp_all [Preadditive.add_comp]

lemma act_comp_apply (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) (q : ℤ) (x : (P.obj (op Z)).E q) :
    (act P (comp f g)).f q x = (act P f).f q ((act P g).f q x) := by simp

lemma act_sum_apply {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y))
    (q : ℤ) (x : (P.obj (op Y)).E q) :
    (act P (∑ i ∈ s, f i)).f q x = ∑ i ∈ s, (act P (f i)).f q x := by
  let ev : (P.obj (op Y) ⟶ P.obj (op X)) →+ (P.obj (op X)).E q :=
    ⟨⟨fun g => g.f q x, rfl⟩, fun _ _ => rfl⟩
  exact map_sum (ev.comp (act P)) f s

/-- Matrix evaluation identity. -/
lemma act_mat {ι κ : Type*} [Fintype ι] [Fintype κ] {Y : ι → C} {Z : κ → C}
    (f : ∀ i, X ⟶ℤ Y i) (g : ∀ i j, Y i ⟶ℤ Z j)
    (q : ℤ) (x : ∀ j, (P.obj (op (Z j))).E q) :
    ∑ j, (act P (∑ i, comp (f i) (g i j))).f q (x j) =
      ∑ i, (act P (f i)).f q (∑ j, (act P (g i j)).f q (x j)) := by
  simp_rw [act_sum_apply, act_comp_apply, map_sum]
  rw [Finset.sum_comm]

@[simp] lemma act_delta {ι : Type*} [Fintype ι] (X : ι → C) (i : ι)
    (q : ℤ) (x : ∀ j, (P.obj (op (X j))).E q) :
    ∑ j, (act P (delta X i j)).f q (x j) = x i := by
  rw [Fintype.sum_eq_single i (fun j h => by simp [h.symm])]
  simp

end ZArrow

namespace Cell

/-- A total cochain with components indexed by both cell and internal
degree; forced zero outside the correct degree. This reduces the
dependent-type overhead of working with totals. -/
structure Cochain (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) where
  val (i : A.ι) (q : ℤ) : (P.obj (op (A.X i))).E q
  supp (i : A.ι) (q : ℤ) : A.deg i + q ≠ n → val i q = 0

variable {A B D : Cell C} {P : Cᵒᵖ ⥤ Cx.{w}} {l m n : ℤ}

namespace Cochain

lemma val_injective : Function.Injective (val : A.Cochain P n → _) := by
  rintro ⟨⟩ ⟨⟩ h; cases h; rfl

@[ext] lemma ext {x y : A.Cochain P n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  val_injective (funext fun i => funext (h i))

instance : Zero (A.Cochain P n) := ⟨⟨0, by simp⟩⟩
instance : Neg (A.Cochain P n) := ⟨fun x => ⟨-x.val, fun i q h => by simp [x.supp i q h]⟩⟩
instance : Add (A.Cochain P n) := ⟨fun x y => ⟨x.val + y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance : Sub (A.Cochain P n) := ⟨fun x y => ⟨x.val - y.val,
  fun i q h => by simp [x.supp i q h, y.supp i q h]⟩⟩
instance : SMul ℕ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance : SMul ℤ (A.Cochain P n) := ⟨fun a x => ⟨a • x.val,
  fun i q h => by simp [x.supp i q h]⟩⟩
instance : AddCommGroup (A.Cochain P n) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma val_zero (i q) : (0 : A.Cochain P n).val i q = 0 := rfl
@[simp] lemma val_add (x y : A.Cochain P n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : A.Cochain P n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : A.Cochain P n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : A.Cochain P n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

/-- Matrix action, with degree supplied by a support condition. -/
def mat (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0) :
    B.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => ∑ j, (act P (f i j)).f q (x.val j q), fun i q hi =>
    Finset.sum_eq_zero fun j _ => by
      by_cases hj : B.deg j + q = m
      · simp [h i j (by omega)]
      · simp [x.supp j q hj]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; ext; simp [Finset.sum_add_distrib]

@[simp] lemma val_mat (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (x : B.Cochain P m) (i q) :
    (mat f h x).val i q = ∑ j, (act P (f i j)).f q (x.val j q) := rfl

/-- Vertical differential. -/
def vert (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n where
  toFun x := ⟨fun i q => Cx.sign (A.deg i) •
    (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)),
    fun i q hn => by simp [x.supp i (q - 1) (by omega)]⟩
  map_zero' := ext (by simp)
  map_add' := by intros; ext; simp [smul_add]

@[simp] lemma val_vert (h : m + 1 = n) (x : A.Cochain P m) (i q) :
    (vert h x).val i q = Cx.sign (A.deg i) •
      (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q - 1)) := rfl

lemma vert_vert (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (vert h x) = 0 := by ext; simp

lemma vert_mat {m' n' : ℤ} (hm : m + 1 = m') (hn : n + 1 = n')
    (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (h : ∀ i j, A.deg i - B.deg j ≠ n - m → f i j = 0)
    (h' : ∀ i j, A.deg i - B.deg j ≠ n' - m' → f i j = 0)
    (x : B.Cochain P m) :
    vert hn (mat f h x) = Cx.sign (n - m) • mat f h' (vert hm x) := by
  ext i q
  simp only [val_vert, val_mat, val_zsmul, map_zsmul, map_sum,
    Cx.Hom.comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : A.deg i - B.deg j = n - m
  · rw [← mul_smul, ← Cx.sign_add, (by omega : n - m + B.deg j = A.deg i)]
  · simp [h i j hj]

def horiz (h : m + 1 = n) : A.Cochain P m →+ A.Cochain P n :=
  mat A.d (fun _ _ _ => A.d_deg _ _ (by omega))

lemma horiz_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    horiz g (horiz h x) = 0 := by
  ext
  simp only [horiz, val_mat]
  rw [← act_mat]
  simp

lemma vert_horiz (h : l + 1 = m) (g : m + 1 = n) (x : A.Cochain P l) :
    vert g (horiz h x) = -horiz g (vert h x) := by
  unfold horiz
  convert vert_mat h g A.d (fun _ _ _ => A.d_deg _ _ (by omega))
    (fun _ _ _ => A.d_deg _ _ (by omega)) x using 1
  rw [show m - l = 1 by omega, Cx.sign_one, neg_one_smul]

end Cochain
open Cochain

/-- Total cochains on a cell for a presheaf complex. -/
@[implicit_reducible] def coh (A : Cell C) (P : Cᵒᵖ ⥤ Cx) : Cx where
  E n := .of (A.Cochain P n)
  d h := show A.Cochain P _ →+ A.Cochain P _ from horiz h + vert h
  d_d {i j k} h g x := by
    change A.Cochain P i at x
    simp [vert_vert, horiz_horiz, vert_horiz]

@[ext] lemma coh_ext {x y : (A.coh P).E n} (h : ∀ i q, x.val i q = y.val i q) : x = y :=
  Cochain.ext h

@[simp] lemma val_zero (i q) : (0 : (A.coh P).E n).val i q = 0 := rfl
@[simp] lemma val_add (x y : (A.coh P).E n) (i q) :
    (x + y).val i q = x.val i q + y.val i q := rfl
@[simp] lemma val_neg (x : (A.coh P).E n) (i q) :
    (-x).val i q = -x.val i q := rfl
@[simp] lemma val_sub (x y : (A.coh P).E n) (i q) :
    (x - y).val i q = x.val i q - y.val i q := rfl
@[simp] lemma val_nsmul (a : ℕ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl
@[simp] lemma val_zsmul (a : ℤ) (x : (A.coh P).E n) (i q) :
    (a • x).val i q = a • x.val i q := rfl

def ev (A : Cell C) (P : Cᵒᵖ ⥤ Cx) (n : ℤ) (i : A.ι) (q : ℤ) :
    (A.coh P).E n →+ (P.obj (op (A.X i))).E q where
  toFun x := x.val i q
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma ev_apply (x : (A.coh P).E n) (i q) : A.ev P n i q x = x.val i q := rfl

@[simp] lemma val_sum {ι : Type*} (s : Finset ι) (x : ι → (A.coh P).E n) (i q) :
    (∑ a ∈ s, x a).val i q = ∑ a ∈ s, (x a).val i q := map_sum (A.ev P n i q) x s

lemma val_d (h : m + 1 = n) (x : (A.coh P).E m) (i q) :
    ((A.coh P).d h x).val i q =
      ∑ j, (act P (A.d i j)).f q (x.val j q) +
      Cx.sign (A.deg i) • (P.obj (op (A.X i))).d (sub_add_cancel q 1) (x.val i (q-1)) :=
  rfl

lemma val_d' (h : m + 1 = n) (x : (A.coh P).E m) (i) {q q' : ℤ} (hq : q + 1 = q') :
    ((A.coh P).d h x).val i q' =
      ∑ j, (act P (A.d i j)).f q' (x.val j q') +
      Cx.sign (A.deg i) • (P.obj (op (A.X i))).d hq (x.val i q) := by
  obtain rfl : q = q' - 1 := by omega
  rfl

variable (P)

def Cochain.pull (f : A ⟶ B) (n : ℤ) : B.Cochain P n →+ A.Cochain P n :=
  mat f.f (fun _ _ _ => f.f_deg _ _ (by omega))

lemma Cochain.vert_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    vert h (pull P f m x) = pull P f n (vert h x) := by
  unfold pull
  convert vert_mat h h f.f (fun _ _ _ => f.f_deg _ _ (by omega))
    (fun _ _ _ => f.f_deg _ _ (by omega)) x using 1
  rw [sub_self, Cx.sign_zero, one_smul]

lemma Cochain.horiz_pull (f : A ⟶ B) (h : m + 1 = n) (x : B.Cochain P m) :
    horiz h (pull P f m x) = pull P f n (horiz h x) := by
  ext
  simp only [horiz, pull, val_mat]
  rw [← act_mat, ← act_mat]
  simp_rw [f.comm]

/-- Pullback of cochains. -/
def pull (f : A ⟶ B) : B.coh P ⟶ A.coh P where
  f n := Cochain.pull P f n
  comm h x :=
    show horiz h (Cochain.pull P f _ x) + vert h (Cochain.pull P f _ x) =
      Cochain.pull P f _ (horiz h x + vert h x) from
    by rw [map_add, horiz_pull, vert_pull]

lemma val_pull (f : A ⟶ B) (x : (B.coh P).E n) (i q) :
    ((Cell.pull P f).f n x).val i q = ∑ j, (act P (f.f i j)).f q (x.val j q) := rfl

@[simp] lemma pull_id (A : Cell C) : pull P (𝟙 A) = 𝟙 _ := by
  ext; simp [val_pull]

@[simp] lemma pull_comp (f : A ⟶ B) (g : B ⟶ D) :
    pull P (f ≫ g) = pull P g ≫ pull P f := by
  ext
  simp only [val_pull, comp_f, Cx.comp_f, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [act_mat]

@[simp] lemma pull_zero : pull P (0 : A ⟶ B) = 0 := by
  ext; simp [val_pull]

@[simp] lemma pull_add (f g : A ⟶ B) :
    pull P (f + g) = pull P f + pull P g := by
  ext; simp [val_pull, Finset.sum_add_distrib]

def pullAdd : (A ⟶ B) →+ (B.coh P ⟶ A.coh P) where
  toFun := pull P
  map_zero' := pull_zero P
  map_add' := pull_add P

@[simp] lemma pullAdd_apply (f : A ⟶ B) : pullAdd P f = pull P f := rfl

@[simp] lemma pull_neg (f : A ⟶ B) : pull P (-f) = -pull P f :=
  map_neg (pullAdd P) f

@[simp] lemma pull_sub (f g : A ⟶ B) : pull P (f - g) = pull P f - pull P g :=
  map_sub (pullAdd P) f g

@[simp] lemma pull_nsmul (n : ℕ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_nsmul (pullAdd P) n f

@[simp] lemma pull_zsmul (n : ℤ) (f : A ⟶ B) : pull P (n • f) = n • pull P f :=
  map_zsmul (pullAdd P) n f

lemma pull_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    pull P (∑ i ∈ s, f i) = ∑ i ∈ s, pull P (f i) :=
  map_sum (pullAdd P) f s

def cohFunctor : (Cell C)ᵒᵖ ⥤ Cx where
  obj A := A.unop.coh P
  map f := pull P f.unop
  map_id _ := pull_id P _
  map_comp _ _ := pull_comp P _ _

lemma cohFunctor_obj (A : (Cell C)ᵒᵖ) : (cohFunctor P).obj A = A.unop.coh P := rfl
lemma cohFunctor_map {A B : (Cell C)ᵒᵖ} (f : A ⟶ B) :
    (cohFunctor P).map f = pull P f.unop := rfl

def pullIso (e : A ≅ B) : B.coh P ≅ A.coh P where
  hom := pull P e.hom
  inv := pull P e.inv
  hom_inv_id := by rw [← pull_comp, e.inv_hom_id, pull_id]
  inv_hom_id := by rw [← pull_comp, e.hom_inv_id, pull_id]

@[simp] lemma pullIso_hom (e : A ≅ B) : (pullIso P e).hom = pull P e.hom := rfl
@[simp] lemma pullIso_inv (e : A ≅ B) : (pullIso P e).inv = pull P e.inv := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (pull P f) := (pullIso P (asIso f)).isIso_hom

end Cell
end OAI.NumberTheory.Transcendence
