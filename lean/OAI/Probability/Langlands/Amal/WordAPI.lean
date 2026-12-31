module

public import OAI.Probability.Langlands.Amal.WordTensor
public import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict
public import Mathlib.Order.Filter.AtTopBot.Finite
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.FunctorExt
import OAI.Probability.Langlands.Amal.Alg.AlgOps
public import OAI.Probability.Langlands.Amal.Tuple

/-!
# Flattening

The additive flattening functor forgets degrees. It intertwines tensor
with zip by a natural isomorphism. On the right plain leg it is an
honest module functor (with a *different* comparison than for zip).
Every finite family of arrows lifts using a sufficiently large degree.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.Probability.Langlands.Amal.Words

open CategoryTheory.Langlands

open scoped Ac
open Alg Bar ActionA Filter

variable {Λ κ : Type} {A : Ac.{0}}

local notation "S" => Slots Λ κ
local notation "C" => Words Λ κ A

@[instance_reducible] def coeffOf (X : C) : A := (bar X).b

/-- Homogeneous lift. -/
@[instance_reducible] def atDeg (Λ : Type) (d : Degree κ) (U : A) : Words Λ κ A :=
  lift Λ (whole d U)

theorem large_lift {U V : A} (f : Arr S U V) :
    ∀ᶠ d : Degree κ in atTop, ∃ g : Mor (atDeg Λ d U) (atDeg Λ d V), strip g = f := by
  induction f using Alg.ind with
  | add _ _ h k =>
    filter_upwards [h,k]
    rintro d ⟨g,hg⟩ ⟨g',hg'⟩
    exact ⟨g+g', by rw [strip_add, hg, hg']⟩
  | atom e a =>
    obtain ⟨d,hd⟩ := e.fits_some
    filter_upwards [eventually_ge_atTop d] with d' hd'
    exact ⟨wrap _ _ _ (.atom (whole_cell d' a) (hd.mono hd')), rfl⟩

variable [Tensor A]

def flatMul : BiAI (zipBi.pre flat flat) ((tensorBi C).post flat) where
  app X Y := packIso (bar X) (bar Y)
  natural {X X' Y Y'} f g := by
    change zip (strip f) (strip g) ≫ₐ (packIso (bar X') (bar Y')).hom =
      (packIso (bar X) (bar Y)).hom ≫ₐ
      ten (bar X) (bar X') (bar Y) (bar Y') (strip f) (strip g)
    rw [ten, IsoA.hom_inv_seq]

local notation "M" => whole (0 : Degree κ)

/-- Right A-module structure comparison is identity on coefficients. -/
@[instance_reducible] def flatMod : ModFun ((regular C).restrict includeBase) (action S A) where
  toAF := flat
  move X U := .refl (obj S ((bar X).b ⊗ₒ U))
  natural f a := by
    change Alg.pair (strip f) (atom 1 a) ≫ₐ aid _ =
      aid _ ≫ₐ strip (f ⊗ₐ includeBase.map a)
    rw [strip_right, Mor.seq_aid]
    exact (Mor.aid_seq _).symm

  assoc X U V := by
    let Z := bar X
    let r := atom (1 : S) (tAssoc Z.b U V).hom
    change Alg.pair (aid (obj S (Z.b ⊗ₒ U))) (aid (obj S V)) ≫ₐ aid _ ≫ₐ
      r ≫ₐ ten Z Z (join (M U) (M V)) (M (U ⊗ₒ V)) (atom 1 (aid Z.b))
        (atom 1 (aid (U ⊗ₒ V))) = r ≫ₐ aid _
    rw [pair_aid, ten_straight (straight_id Z) (collapse U V), tMap_aid, ← aid_eq,
        Mor.aid_seq, Mor.aid_seq]
  unit X := by
    let r := atom (1 : S) (tRUnit (bar X).b).hom
    change aid _ ≫ₐ ten (bar X) (bar X) (emp κ A) (emp κ A) (aid _) (aid _) ≫ₐ r = r
    rw [ten_id, Mor.aid_seq, Mor.aid_seq]

end OAI.Probability.Langlands.Amal.Words

/-!
# Relabeling the palette on words
-/


namespace OAI.Probability.Langlands.Amal

open scoped Ac

variable {Λ κ : Type} (σ : Equiv.Perm κ)

abbrev Degree.perm (σ : Equiv.Perm κ) (d : Degree κ) : Degree κ :=
  ⟨fun i => d (σ.symm i), d.finite.preimage σ.symm.injective.injOn⟩

namespace Slots

abbrev perm (σ : Equiv.Perm κ) : Slots Λ κ →* Slots Λ κ :=
  color σ.toEmbedding

theorem row_perm (x : Slots Λ κ) (i) : (perm σ x).row i = x.row (σ.symm i) := by
  simpa [perm] using row_color σ.toEmbedding x (σ.symm i)

theorem Fits.perm {x : Slots Λ κ} {d : Degree κ} (h : x.Fits d) :
    (Slots.perm σ x).Fits (d.perm σ) := by
  intro i
  rw [row_perm]
  exact h _

theorem perm_braid (d e : Degree κ) :
    perm (Λ := Λ) σ (braid d e) = braid (d.perm σ) (e.perm σ) := by
  exact ext fun i => by rw [row_perm]; rfl

theorem perm_shift (d : Degree κ) (x : Slots Λ κ) :
    perm σ (shift d x) = shift (d.perm σ) (perm σ x) :=
  ext fun i => by rw [row_perm, row_shift, row_shift, row_perm]

end Slots

variable {A : Ac.{0}}

local notation "S" => Slots Λ κ

open Alg

namespace Bar

abbrev dye (σ : Equiv.Perm κ) (X : Bar κ A) : Bar κ A :=
  { X with d := fun i => (X.d i).perm σ }

variable {X X' Y Y' : Bar κ A}

theorem Cell.dye {a : Mor X.b X'.b} {i i'} (ha : Cell X X' i i' a) :
    Cell (X.dye σ) (X'.dye σ) i i' a :=
  ⟨congrArg (Degree.perm σ) ha.deg, ha.left, ha.right⟩

variable {f : Arr (Slots Λ κ) X.b X'.b} {g : Arr (Slots Λ κ) Y.b Y'.b}

theorem Graded.dye (hf : Graded X X' f) :
    Graded (X.dye σ) (X'.dye σ) (push (Slots.perm σ) f) := by
  induction hf with
  | zero => rw [push_zero]; exact .zero
  | add _ _ h k => rw [push_add]; exact h.add k
  | atom ha he => rw [push_atom]; exact .atom (ha.dye σ) (he.perm σ)

variable [Tensor A]

theorem perm_ten (hf : Graded X X' f) (hg : Graded Y Y' g) :
    push (Slots.perm σ) (ten X X' Y Y' f g) =
    ten (X.dye σ) (X'.dye σ) (Y.dye σ) (Y'.dye σ)
      (push (Slots.perm σ) f) (push (Slots.perm σ) g) := by
  induction hf with
  | zero => simp
  | add => simp -index only [add_ten, push_add, *]
  | atom ha he =>
    induction hg with
    | zero => simp
    | add => simp -index only [ten_add, push_add, *]
    | atom hb hd =>
      rw [ten_atom ha hb he hd, push_atom, push_atom, push_atom,
          ten_atom (ha.dye σ) (hb.dye σ) (he.perm σ) (hd.perm σ), map_mul, Slots.perm_shift]

theorem perm_cross (X Y : Bar κ A) :
    push (Slots.perm (Λ := Λ) σ) (cross X Y) = cross (X.dye σ) (Y.dye σ) := by
  unfold cross twist
  rw [push_seq, push_sum]
  simp only [push_atom, map_one, Slots.perm_braid]

end Bar
namespace Words

open Bar

variable [Tensor A]

local notation "C" => Words Λ κ A

omit [Tensor A] in
theorem push_whole {U V : A} (a : Mor U V) :
    push (Slots.perm σ) (atom (1 : S) a) = atom 1 a := by simp

@[instance_reducible] def recolor (σ : Equiv.Perm κ) : TFun C C where
  obj X := lift Λ ((bar X).dye σ)
  map f := wrap _ _ _ ((graded f).dye σ)
  map_aid X := ext (push_aid _ (bar X).b)
  map_seq f g := ext (push_seq _ (strip f) (strip g))
  map_add f g := ext (push_add _ (strip f) (strip g))
  mul _ _ := .refl _
  unit := .refl _
  mul_nat f g := by
    dsimp only [IsoA.refl]
    erw [Mor.seq_aid, Mor.aid_seq]
    exact ext (perm_ten σ (graded f) (graded g)).symm
  assoc X Y Z := by
    dsimp only [IsoA.refl]
    erw [tMap_aid, tMap_aid, Mor.aid_seq, Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]
    exact ext (push_whole σ (tAssoc (bar X).b (bar Y).b (bar Z).b).hom)
  braid X Y := by
    dsimp only [IsoA.refl]
    erw [Mor.aid_seq, Mor.seq_aid]
    exact ext (perm_cross σ (bar X) (bar Y))
  lunit X := by
    dsimp only [IsoA.refl]
    erw [tMap_aid, Mor.aid_seq, Mor.aid_seq]
    exact ext (push_whole σ (tLUnit (bar X).b).hom)

  runit X := by
    dsimp only [IsoA.refl]
    erw [tMap_aid, Mor.aid_seq, Mor.aid_seq]
    exact ext (push_whole σ (tRUnit (bar X).b).hom)

theorem strip_recolor {X Y : C} (f : Mor X Y) :
    strip ((recolor σ).map f) = push (Slots.perm σ) (strip f) := rfl

theorem recolor_one : recolor 1 = TFun.id C := by
  refine TFun.hext (fun _ => rfl) ?_ (fun _ _ => .rfl) .rfl
  intro X Y f
  apply heq_of_eq
  apply ext
  change push (Slots.perm 1) (strip f) = strip f
  have h : Slots.perm (1 : Equiv.Perm κ) = MonoidHom.id S :=
    MonoidHom.ext fun x => Slots.color_refl x
  rw [h, push_id]

theorem recolor_seq (τ : Equiv.Perm κ) :
    ((recolor σ).seq (recolor τ) : TFun C C) = recolor (τ * σ) := by
  refine TFun.hext (fun _ => rfl) ?_ ?_ ?_
  · intro X Y f
    apply heq_of_eq
    apply ext
    change push (Slots.perm τ) (push (Slots.perm σ) (strip f)) =
      push (Slots.perm (τ * σ)) (strip f)
    have h : Slots.perm (Λ := Λ) (τ * σ) = (Slots.perm τ).comp (Slots.perm σ) :=
      MonoidHom.ext fun x => Slots.color_trans σ.toEmbedding τ.toEmbedding x
    rw [h, push_push]
  · intro X Y
    apply heq_of_eq
    apply IsoA.ext
    change aid _ ≫ₐ (recolor τ).map (aid ((recolor σ) (X ⊗ₒ Y))) = aid _
    rw [Mor.aid_seq, AF.map_aid]
  · apply heq_of_eq
    apply IsoA.ext
    change aid _ ≫ₐ (recolor τ).map (aid (tUnit C)) = aid _
    rw [Mor.aid_seq, AF.map_aid]

theorem recolor_base :
    (includeBase : TFun A C).seq (recolor σ) = includeBase := by
  refine TFun.hext (fun _ => rfl) ?_ ?_ ?_
  · intro U V a
    exact heq_of_eq (ext (push_whole σ a))
  · intro U V
    apply heq_of_eq
    apply IsoA.ext
    apply ext
    change aid _ ≫ₐ push (Slots.perm σ) (aid (obj S (U ⊗ₒ V))) = aid _
    rw [Mor.aid_seq, push_aid]
  · apply heq_of_eq
    apply IsoA.ext
    change aid _ ≫ₐ (recolor σ).map (aid (tUnit C)) = aid _
    rw [Mor.aid_seq, AF.map_aid]

end Words

end OAI.Probability.Langlands.Amal

/-!
# Generator battery
-/


namespace OAI.Probability.Langlands.Amal

variable {Λ κ : Type}

open Classical in
def Degree.mark (c : κ) : Degree κ :=
  ⟨fun i => if i = c then 1 else 0,
   (Set.finite_singleton c).subset (fun i h => by
     by_contra hi
     exact h (ite_eq_right hi))⟩

theorem Degree.perm_mark (σ : Equiv.Perm κ) (c) :
    (mark c).perm σ = mark (σ c) := by
  classical
  ext i
  simp [mark]
  exact if_congr (σ.symm_apply_eq) rfl rfl

theorem Slots.single_tag_fits (c : κ) (w : List Λ) :
    (single c (Rotor.tag 0 w)).Fits (Degree.mark c) := by
  intro i
  by_cases hi : i=c
  · subst i
    rw [row_single_eq]
    exact Rotor.tag_on (by simp [Degree.mark]) _
  · rw [row_single_ne hi]
    exact Rotor.one_on

namespace Words

open scoped Ac
open Alg Slots Bar

variable {A : Ac.{0}} [Tensor A]

local notation "S" => Slots Λ κ
local notation "C" => Words Λ κ A

@[instance_reducible] def gen (c : κ) : Tuple Λ C where
  obj := atDeg Λ (Degree.mark c) (tUnit A)
  op l := wrap _ _ _ (.atom (whole_cell (Degree.mark c) (aid (tUnit A))) (single_tag_fits c [l]))

theorem strip_gen (c : κ) (l : Λ) :
    strip ((gen (A := A) c).op l) = atom (single c (Rotor.tag 0 [l])) (aid (tUnit A)) := rfl

theorem recolor_gen (σ : Equiv.Perm κ) (c) :
    ((gen c : Tuple Λ C).map (recolor σ).toAF).Same (gen (σ c)) := by
  have h : Straight (whole ((Degree.mark c).perm σ) (tUnit A))
      (whole (Degree.mark (σ c)) (tUnit A)) (aid (tUnit A)) := by
    rw [Degree.perm_mark]
    exact straight_id _
  refine ⟨threadIso _ _ (.refl (tUnit A)) h, ?_⟩
  intro l
  apply ext
  change push (color σ.toEmbedding) (atom (single c (Rotor.tag 0 [l])) (aid (tUnit A))) ≫ₐ
      aid _ = aid _ ≫ₐ atom (single (σ c) (Rotor.tag 0 [l])) (aid (tUnit A))
  simp

end Words

end OAI.Probability.Langlands.Amal
