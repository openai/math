/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.ZoneDim
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Objects and elements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G}

/-- The fundamental objects of our category: (bounded) subquotients. -/
@[ext]
protected structure Obj (C : HX G kx) where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace Obj

variable {C : HX G kx} {s : Obs G}

/-! ## Legality -/

instance : Law C.Obj
    ((internalSpace Dyn.{1}).prod (C.zoneSpace.prod C.zoneSpace)) :=
  Law.pull (β := (Σ A : kx.Wire, C.Zone A × C.Zone A)) (fun X => ⟨X.wire,X.num,X.den⟩)

instance : AllLegal C.Obj :=
  ⟨fun X I => ⟨legal_all X.wire I,legal_all X.num I,legal_all X.den I⟩⟩

@[legal] theorem legal_mk : Legal (@Obj.mk G kx C) := by
  legal_intro I A hA U hU V hV h hh
  exact ⟨hA,hU,hV⟩

@[legal] theorem legal_wire : Legal (@wire G kx C) := legal_fun fun _ _ h => h.1
@[legal] theorem legal_num : Legal (@num G kx C) := legal_fun fun _ _ h => h.2.1
@[legal] theorem legal_den : Legal (@den G kx C) := legal_fun fun _ _ h => h.2.2


/-! ## Representatives -/

def El (X : C.Obj) (s : Obs G) : Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)

instance (X : C.Obj) : AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))

def view (X : C.Obj) (p : C.Pin s X.wire) (h : p ∈ₕ X.num) : X.El s :=
  QuotientAddGroup.mk (⟨p,h⟩ : C.repr s X.num)

variable {X : C.Obj} {p q : C.Pin s X.wire}

@[elab_as_elim] theorem El.ind {motive : X.El s → Prop} (x : X.El s)
    (view : ∀ p h, motive (X.view p h)) : motive x :=
  QuotientAddGroup.induction_on x (fun p => view p.1 p.2)

@[simp] theorem view_eq {h : p ∈ₕ X.num} {k : q ∈ₕ X.num} :
    X.view p h = X.view q k ↔ p - q ∈ₕ X.den :=
  QuotientAddGroup.eq_iff_sub_mem

@[simp] theorem view_zero (X : C.Obj) :
    X.view 0 X.num.zero_mem = (0 : X.El s) := rfl

@[simp] theorem view_eq_zero {h : p ∈ₕ X.num} :
    X.view p h = 0 ↔ p ∈ₕ X.den := by rw [← view_zero, view_eq, sub_zero]

@[simp] theorem add_view {h : p ∈ₕ X.num} {k : q ∈ₕ X.num} :
    X.view p h + X.view q k = X.view (p+q) (X.num.add_mem h k) := rfl

@[simp] theorem neg_view {h : p ∈ₕ X.num} :
    -X.view p h = X.view (-p) (X.num.neg_mem h) := rfl

@[simp] theorem sub_view {h : p ∈ₕ X.num} {k : q ∈ₕ X.num} :
    X.view p h - X.view q k = X.view (p-q) (X.num.sub_mem h k) := rfl

theorem exists_view {P : X.El s → Prop} :
    (∃ x, P x) ↔ ∃ p h, P (X.view p h) := by
  constructor
  · rintro ⟨x,H⟩
    induction x using El.ind
    exact ⟨_,_,H⟩
  · exact fun ⟨_,_,H⟩ => ⟨_,H⟩

theorem forall_view {P : X.El s → Prop} :
    (∀ x, P x) ↔ ∀ p h, P (X.view p h) :=
  ⟨fun H _ _ => H _, fun H x => El.ind x H⟩

instance : Law (X.El s) (C.pinSpace s).witness :=
  Law.present (fun p x => ∃ h, x = X.view p h)

@[legal] theorem legal_view : Legal (@view G kx C s) := by
  legal_intro I X hX p hp h hh
  exact (plot_present (fun i p x => ∃ h, x = (X i).view p h) _).mpr
    ⟨p,hp,fun i => ⟨h i,rfl⟩⟩

instance : AllLegal (X.El s) := ⟨by
  intro x
  induction x using El.ind
  legal⟩

theorem plot_el {I : Probe} {X : I → C.Obj} {x : ∀ i, (X i).El s} (hx : Plot x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Plot p ∧
      ∃ h : ∀ i, p i ∈ₕ (X i).num, x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,H⟩ := (plot_present (fun i p x => ∃ h, x = (X i).view p h) _).mp hx
  choose h e using H
  exact ⟨p,hp,h,funext e⟩

@[legal] theorem legal_zero : Legal (fun X : C.Obj => (0 : X.El s)) := by
  simp only [← view_zero]; legal

@[legal] theorem legal_add :
    Legal (fun (X : C.Obj) (x y : X.El s) => x + y) := by
  legal_intro I X hX x hx y hy
  obtain ⟨p,hp,h,rfl⟩ := plot_el hx
  obtain ⟨q,hq,k,rfl⟩ := plot_el hy
  simp only [add_view]
  legal

@[legal] theorem legal_neg : Legal (fun (X : C.Obj) (x : X.El s) => -x) := by
  legal_intro I X hX x hx
  obtain ⟨p,hp,h,rfl⟩ := plot_el hx
  simp only [neg_view]
  legal

@[legal] theorem legal_sub :
    Legal (fun (X : C.Obj) (x y : X.El s) => x - y) := by
  simp only [sub_eq_add_neg]; legal

end Obj
end OAI.NumberTheory.RankCircuits.HX
