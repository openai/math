module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# Concrete length categories

A `Stage` is an additive positive-primitive environment. It designates objects
(structures on actual additive groups) and cuts (actual subgroups). Cuts are
closed under the finite lattice and PP operations, with a real length. Maps
are graph cuts. Everything here is literal, not modulo "almost equality":
even at an ultralimit we'll arrange this, building new underlying groups.

The construction interface uses a generating supply of maps ("wires").
They needn't exhaust the maps. Users can ignore this choice.

For the weak curve calculus in the FS construction. See also OAI.NumberTheory.RankCircuits.HX
(nonstandard variant). We need a different foundation here: real mass,
metric completeness up to Cauchy sequences of cuts independent of legality,
possibly many scales of weight through replications, a category of neutral
windows as a Stage in its own right.

Users:
* `C : Stage`, `X : C.Obj`, `U : X.Cut`, `x : X`, `x ∈ U`.
* `open OAI.NumberTheory.HeckeWeil.AR`; `len U`, `gap U V`, `X.vol`.
* `X ×ₒ Y`, `C.pi X`, `U.sub`, `U.quot`, `D.interval N`.
* `f : X ⟶ₒ Y`. `f.map`, `f.comap`, `f.ker`, `f.range`, `f.graph`.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness

structure Stage where
  Mark : (α : Type 1) → [AddCommGroup α] → Type 2
  adm {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → Prop
  wt {α : Type 1} [AddCommGroup α] (X : Mark α) : AddSubgroup α → ℝ
  wire {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddSubgroup (α →+ β)

  mp {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) : Mark (α × β)
  mPi {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (X : ∀ i, Mark (α i)) : Mark (∀ i, α i)
  ms {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) :
    adm X U → Mark U
  mq {α : Type 1} [AddCommGroup α] (X : Mark α) (U : AddSubgroup α) :
    adm X U → Mark (α ⧸ U)
  mt {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) : (α ≃+ β) → Mark β

  adm_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊥
  adm_top {α : Type 1} [AddCommGroup α] (X : Mark α) : adm X ⊤
  adm_inf {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → adm X (U ⊓ V)
  adm_sup {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → adm X (U ⊔ V)
  wt_bot {α : Type 1} [AddCommGroup α] (X : Mark α) : wt X ⊥ = 0
  wt_mono {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → U ≤ V → wt X U ≤ wt X V
  wt_val {α : Type 1} [AddCommGroup α] (X : Mark α) {U V} :
    adm X U → adm X V → wt X (U ⊓ V) + wt X (U ⊔ V) = wt X U + wt X V

  adm_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {U} : f ∈ wire X Y → adm X U → adm Y (U.map f)
  adm_comap {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {V} : f ∈ wire X Y → adm Y V → adm X (V.comap f)
  wt_map {α β : Type 1} [AddCommGroup α] [AddCommGroup β] {X : Mark α} {Y : Mark β}
    {f : α →+ β} {U} : f ∈ wire X Y → adm X U →
      wt Y (U.map f) + wt X (U ⊓ f.ker) = wt X U

  wid {α : Type 1} [AddCommGroup α] (X : Mark α) : AddMonoidHom.id α ∈ wire X X
  wcomp {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : β →+ γ} {g : α →+ β} :
    f ∈ wire Y Z → g ∈ wire X Y → f.comp g ∈ wire X Z
  wpair {α β γ : Type 1} [AddCommGroup α] [AddCommGroup β] [AddCommGroup γ]
    {X : Mark α} {Y : Mark β} {Z : Mark γ} {f : α →+ β} {g : α →+ γ} :
    f ∈ wire X Y → g ∈ wire X Z → f.prod g ∈ wire X (mp Y Z)
  wfst {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddMonoidHom.fst α β ∈ wire (mp X Y) X
  wsnd {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (Y : Mark β) :
    AddMonoidHom.snd α β ∈ wire (mp X Y) Y
  weval {ι : Type} [Finite ι] {α : ι → Type 1} [∀ i, AddCommGroup (α i)]
    (X : ∀ i, Mark (α i)) (i : ι) :
    Pi.evalAddMonoidHom α i ∈ wire (mPi X) (X i)
  wincl {α : Type 1} [AddCommGroup α] (X : Mark α)
    (U : AddSubgroup α) (h : adm X U) : U.subtype ∈ wire (ms X U h) X
  wproj {α : Type 1} [AddCommGroup α] (X : Mark α)
    (U : AddSubgroup α) (h : adm X U) :
    QuotientAddGroup.mk' U ∈ wire X (mq X U h)
  wtrans {α β : Type 1} [AddCommGroup α] [AddCommGroup β] (X : Mark α) (e : α ≃+ β) :
    e.toAddMonoidHom ∈ wire X (mt X e)

namespace Stage

structure Obj (C : Stage) where
  α : Type 1
  [group : AddCommGroup α]
  mark : C.Mark α

attribute [instance] Obj.group

variable {C : Stage}

instance : CoeSort C.Obj (Type 1) := ⟨Obj.α⟩

/-- Finite product (elements definitionally tuples). -/
@[implicit_reducible] def pi (C : Stage) {ι : Type} [Finite ι] (X : ι → C.Obj) : C.Obj :=
  ⟨∀ i, X i, C.mPi fun i => (X i).mark⟩

namespace Obj

@[implicit_reducible] def prod (X Y : C.Obj) : C.Obj := ⟨X × Y, C.mp X.mark Y.mark⟩

infixr:35 " ×ₒ " => OAI.NumberTheory.ShaFiniteness.Stage.Obj.prod

@[implicit_reducible] def transport (X : C.Obj) {β : Type 1} [AddCommGroup β] (e : X ≃+ β) : C.Obj :=
  ⟨β, C.mt X.mark e⟩

structure Cut (X : C.Obj) where
  sg : AddSubgroup X
  adm : C.adm X.mark sg

variable {X Y Z : C.Obj}

namespace Cut

theorem sg_injective : Function.Injective (sg : X.Cut → _) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl

-- Explicit membership rather than a subtype definition.
instance : Membership X X.Cut := ⟨fun U x => x ∈ U.sg⟩

@[ext] theorem ext {U V : X.Cut} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  sg_injective (SetLike.ext h)

@[simp] theorem mem_sg {U : X.Cut} {x : X} : x ∈ U.sg ↔ x ∈ U := Iff.rfl


@[simp] theorem zero_mem (U : X.Cut) : (0:X) ∈ U := U.sg.zero_mem
theorem add_mem (U : X.Cut) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : x + y ∈ U :=
  U.sg.add_mem hx hy
theorem neg_mem (U : X.Cut) {x : X} (hx : x ∈ U) : -x ∈ U := U.sg.neg_mem hx
theorem sub_mem (U : X.Cut) {x y : X} (hx : x ∈ U) (hy : y ∈ U) : x - y ∈ U :=
  U.sg.sub_mem hx hy

instance : PartialOrder X.Cut where
  __ := PartialOrder.lift sg sg_injective
  le U V := ∀ ⦃x : X⦄, x ∈ U → x ∈ V

instance : ValLat X.Cut where
  inf U V := ⟨_, C.adm_inf _ U.adm V.adm⟩
  sup U V := ⟨_, C.adm_sup _ U.adm V.adm⟩
  inf_le_left U V := inf_le_left (a := U.sg) (b := V.sg)
  inf_le_right U V := inf_le_right (a := U.sg) (b := V.sg)
  le_inf _ _ _ h k := show _ ≤ (_ : AddSubgroup X) ⊓ _ from le_inf h k
  le_sup_left U V := le_sup_left (a := U.sg) (b := V.sg)
  le_sup_right U V := le_sup_right (a := U.sg) (b := V.sg)
  sup_le _ _ _ h k := show (_ : AddSubgroup X) ⊔ _ ≤ _ from sup_le h k
  len U := C.wt X.mark U.sg
  len_mono := fun {U V} => C.wt_mono _ U.adm V.adm
  len_val U V := C.wt_val _ U.adm V.adm

instance : BoundedOrder X.Cut where
  bot := ⟨_, C.adm_bot _⟩
  top := ⟨_, C.adm_top _⟩
  bot_le U := bot_le (a := U.sg)
  le_top U := le_top (a := U.sg)

theorem le_def {U V : X.Cut} : U ≤ V ↔ ∀ ⦃x : X⦄, x ∈ U → x ∈ V := Iff.rfl
@[simp] theorem sg_le_sg {U V : X.Cut} : U.sg ≤ V.sg ↔ U ≤ V := Iff.rfl

theorem mem_of_le {U V : X.Cut} (h : U ≤ V) {x : X} (hx : x ∈ U) : x ∈ V := h hx

@[simp] theorem mem_inf {U V : X.Cut} {x : X} :
    x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl
theorem mem_sup {U V : X.Cut} {x : X} :
    x ∈ U ⊔ V ↔ ∃ y ∈ U, ∃ z ∈ V, y + z = x := AddSubgroup.mem_sup
@[simp] theorem mem_bot {x : X} : x ∈ (⊥ : X.Cut) ↔ x = 0 := Iff.rfl
@[simp] theorem mem_top {x : X} : x ∈ (⊤ : X.Cut) := trivial

@[simp] theorem len_bot : len (⊥ : X.Cut) = 0 := C.wt_bot _
theorem len_nonneg (U : X.Cut) : 0 ≤ len U := (len_bot (X := X)) ▸ len_mono bot_le

@[implicit_reducible] def sub (U : X.Cut) : C.Obj := ⟨U.sg, C.ms _ _ U.adm⟩
@[implicit_reducible] def quot (U : X.Cut) : C.Obj := ⟨X ⧸ U.sg, C.mq _ _ U.adm⟩


end Cut

def vol (X : C.Obj) : ℝ := len (⊤ : X.Cut)
@[simp] theorem len_top (X : C.Obj) : len (⊤ : X.Cut) = X.vol := rfl
theorem vol_nonneg (X : C.Obj) : 0 ≤ X.vol := Cut.len_nonneg _
theorem Cut.len_le_vol (U : X.Cut) : len U ≤ X.vol := len_mono le_top

end Obj

/-- No zero-length defects. -/
class Strict (C : Stage) : Prop where
  cuts (X : C.Obj) : OAI.NumberTheory.HeckeWeil.AR.Strict X.Cut

attribute [instance] Strict.cuts

instance [C.Strict] (X : C.Obj) : MetricSpace X.Cut := rankMetric _

/-- Complete and strict. -/
class Full (C : Stage) : Prop extends C.Strict where
  complete (X : C.Obj) : CompleteSpace X.Cut

instance [C.Full] (X : C.Obj) : RankLat X.Cut :=
  letI := Full.complete X
  RankLat.of X.Cut Obj.Cut.len_bot fun _ _ => rfl

@[simp] theorem total_cut [C.Full] (X : C.Obj) : total X.Cut = X.vol := rfl


end OAI.NumberTheory.ShaFiniteness.Stage
