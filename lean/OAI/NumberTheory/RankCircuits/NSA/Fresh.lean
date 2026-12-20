module
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Data.Finset.Basic

noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA.ShelfModel

open Filter

public structure Source (K : Type) where
  Coord : Type
  [order : LinearOrder Coord]
  [nonempty : Nonempty Coord]
  after (f : K → Coord) : ∃ i, ∀ k, f k < i
  uf : Ultrafilter (Coord → Finset K)
  fresh (i : Coord) (p : Finset K → (Coord → Finset K) → Prop)
    (hp : ∀ a x y, (∀ j < i, x j = y j) → (p a x ↔ p a y))
    (s : Finset K)
    (win : ∀ a ≥ s, ∀ᶠ x in uf, p a x) : ∀ᶠ x in uf, p (x i) x

namespace Fresh

variable {K C : Type} [LinearOrder C] [WellFoundedLT C]

abbrev U (C K : Type) := Ultrafilter (C → Finset K)

open Classical

omit [WellFoundedLT C] in
def addCoord (i : C) (u : U C K) : U C K :=
  (Ultrafilter.of (atTop : Filter (Finset K))).bind fun a =>
    u.map fun x => Function.update x i a

/-- Take ultrafilter limit, or a default if no coordinates so far. -/
def combine {I : Type} [LinearOrder I] (f : I → U C K) : U C K :=
  if _h : Nonempty I then (Ultrafilter.of atTop).bind f else (pure (fun _ => ∅) : Ultrafilter _)

def before (j : C) : U C K :=
  WellFounded.fix wellFounded_lt (C := fun _ => U C K) (fun j prev =>
    combine (fun i : {i // i < j} => addCoord i.1 (prev i.1 i.2))) j

def through (i : C) : U C K := addCoord i (before i)

omit [LinearOrder C] [WellFoundedLT C] in
theorem combine_ok {I : Type} [LinearOrder I] (p : (C → Finset K) → Prop)
    (f : I → U C K) (g : U C K) (i : I)
    (h : ∀ j ≥ i, (∀ᶠ x in f j, p x) ↔ (∀ᶠ x in g, p x)) :
    (∀ᶠ x in combine f, p x) ↔ (∀ᶠ x in g, p x) := by
  have : Nonempty I := ⟨i⟩
  rw [combine, dite_eq_left this]
  change (∀ᶠ j in Ultrafilter.of (atTop (α := I)), ∀ᶠ x in f j, p x) ↔ _
  rw [eventually_congr (eventually_atTop.mpr ⟨i,h⟩ |>.filter_mono (Ultrafilter.of_le _)), eventually_const]

theorem before_eq (j : C) : (before j : U C K) = combine (fun i : {i // i < j} => through i.1) :=
  WellFounded.fix_eq ..

theorem through_same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k < i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (through i : U C K), p x) ↔ (∀ᶠ x in (before i : U C K), p x) := by
  change (∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
    ∀ᶠ x in (before i : U C K), p (Function.update x i a)) ↔ _
  simp only [show ∀ x a, p (Function.update x i a) ↔ p x from
    fun _ _ => hp _ _ fun _ h => Function.update_of_ne h.ne _ _, eventually_const]

theorem same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k ≤ i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (combine through : U C K), p x) ↔ (∀ᶠ x in (through i : U C K), p x) := by
  apply combine_ok _ _ _ i
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro h
    rcases h.eq_or_lt with rfl | h
    · rfl
    rw [through_same _ _ (fun x y e => hp x y fun _ g => e _ (g.trans_lt h)), before_eq]
    exact combine_ok _ _ _ ⟨i,h⟩ fun k => ih k k.2

def source [Nonempty C] (after : ∀ f : K → C, ∃ i, ∀ k, f k < i) : Source K where
  Coord := C
  after := after
  uf := combine through
  fresh i p hp s win := by
    apply (same i _ (fun x y e => by
      rw [e i le_rfl]
      exact hp _ x y (fun j h => e j h.le))).mpr
    change ∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
      ∀ᶠ x in (before i : U C K), p (Function.update x i a i) (Function.update x i a)
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    refine eventually_atTop.mpr ⟨s,fun a g => ?_⟩
    specialize win a g
    rw [same i _ (fun x y e => hp _ x y (fun j h => e j h.le)), through_same _ _ (hp _)] at win
    simpa only [Function.update_self] using win.mono (fun x hx =>
      (hp a (Function.update x i a) x (fun j h => Function.update_of_ne h.ne ..)).mpr hx)

end Fresh

open Cardinal

public theorem Source.exists (K : Type) [Infinite K] : Nonempty (Source K) := by
  let C := ((2 : Cardinal) ^ #K).ord.ToType
  have h : #K < Order.cof C := by
    rw [Ordinal.cof_toType]
    exact Cardinal.lt_cof_ord_power (aleph0_le_mk K) one_lt_two
  have : Nonempty C := not_isEmpty_iff.mp
    (mt Order.cof_eq_zero_iff.mpr (ne_of_gt (bot_le.trans_lt h)))
  refine ⟨Fresh.source (C := C) fun f => ?_⟩
  by_contra! e
  exact h.not_ge ((Order.cof_le (s := Set.range f) fun i => by
    obtain ⟨k,hk⟩ := e i; exact ⟨_,⟨k,rfl⟩,hk⟩).trans mk_range_le)

attribute [instance] Source.order Source.nonempty

end OAI.NumberTheory.RankCircuits.NSA.ShelfModel
