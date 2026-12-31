module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Gear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Trade
public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic
import OAI.NumberTheory.Langlands.EN.CapBasic

/-!
# Transport displacements over a common register

`Flow x f y g` says state x (register f) can be replaced by y
(register g) without increasing displacements out of the register
(to arbitrary spectator states). This is stronger than preserving
readings on the register. For convenience we require this transport
to respect lowness on the entire label.

Basic operations: tensor with spectator, push through gate, promote,
grade to either side.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Lab

variable {G : Geo finiteKit} {X Y Z : L} {R : Type*}

structure Flow (x : State G X) (f : X → R) (y : State G Y) (g : Y → R) : Prop where
  low : LowAll x 0 → LowAll y 0
  disp (C : AL) (a : R → C) (z) :
    tailDisp y C (a ∘ g) z ≤ tailDisp x C (a ∘ f) z

variable {x : State G X} {f : X → R} {y : State G Y} {g : Y → R} {A : AL}

lemma Maintains.flow {z : State G X} (h : Maintains z x) (f : X → R) :
    Flow x f z f := ⟨h.low,fun _ _ _ => h ..⟩

lemma Flow.maint {z : State G X} (h : Flow x id z id) : Maintains z x :=
  fun C m w => h.disp C m w

namespace Flow

lemma refl (x : State G X) (f : X → R) : Flow x f x f :=
  (Maintains.refl _).flow _

lemma trans {z : State G Z} {k : Z → R}
    (h : Flow x f y g) (i : Flow y g z k) : Flow x f z k :=
  ⟨i.low ∘ h.low, fun C a w => (i.disp C a w).trans (h.disp ..)⟩

lemma map {S : Type*} (h : Flow x f y g) (d : R → S) : Flow x (d ∘ f) y (d ∘ g) :=
  ⟨h.low, fun C a w => h.disp C (a ∘ d) w⟩

lemma post (h : Flow x f y g) {z : State G Y} (e : Maintains z y) :
    Flow x f z g := h.trans (e.flow _)

lemma transport (h : Flow x f y g) {r : Em G A} (a : R → A)
    (hx : Sees r x (a ∘ f)) : Sees r y (a ∘ g) :=
  sees_iff.mpr (le_antisymm ((h.disp A a r.state).trans_eq hx.zero) (miss_nonneg ..))

lemma sees {r : Em G A} {f : X → A} {g : Y → A}
    (h : Flow x f y g) (hx : Sees r x f) : Sees r y g :=
  h.transport id hx

lemma actual {f : X → Ω} {g : Y → Ω} {Q} (h : Flow x f y g)
    (hx : Actual x f Q) : Actual y g Q := fun t ht => h.transport t.f (hx t ht)

lemma ready {B : Bank} {x : State B.geo X} {y : State B.geo Y}
    {f : X → Ω} {g : Y → Ω} (h : Flow x f y g)
    {b t} (hx : Ready B b t x f) : Ready B b t y g :=
  ⟨hx.nonneg,h.low hx.low,h.actual hx.actual⟩

lemma reads {T : Type} [AddCommGroup T] {P : Echo G T}
    {f : X → T} {g : Y → T} (h : Flow x f y g) (hx : LowAll x 0)
    (r : P.Reads x f) : P.Reads y g := by
  induction P using Echo.induct with
  | nil => trivial
  | pair hp hq => exact ⟨hp r.1,hq r.2⟩
  | test p e =>
    exact Echo.reads_test.mpr (fun _ =>
      h.transport (r := e) p (Echo.reads_test.mp r hx))

lemma gate (x : State G X) (e : Gate X Y) (g : Y → R) :
    Flow x (g ∘ e) (push e x) g := by
  refine ⟨fun l C m => ?_, fun C a w => ?_⟩
  · have h : Sees (Em.c G C 0) (push e x) m := by
      rw [sees_iff,miss_push]
      exact (sees_low l ..).zero
    exact h
  · exact ge_of_eq (((carries (rfl : push e x = _)).prod (Carries.refl w)).displacement_eq
      (fun _ => rfl))

private lemma disp_right (x : State G X) (y : State G Y) (C : AL) (a : Y → C) (z) :
    tailDisp (x ⊗ₑ y) C (fun b => a b.2) z ≤ tailDisp y C a z := by
  unfold tailDisp EN.disp
  rw [← displacement_refl_prod (x := x) (y := y ⊗ₑ z)]
  exact le_of_eq ((Carries.assoc x y _).displacement_eq fun _ => rfl)

private lemma disp_left (x : State G X) (y : State G Y) (C : AL) (a : X → C) (z) :
    tailDisp (x ⊗ₑ y) C (fun b => a b.1) z ≤ tailDisp x C a z := by
  rw [← push_swap y x]
  exact ((gate (y ⊗ₑ x) (.swap ..) Prod.fst).disp C a z).trans (disp_right y x C a z)

variable [Gear] [Control G]

lemma left (x : State G X) (f : X → R) (hy : LowAll y 0) :
    Flow x f (x ⊗ₑ y) (fun a => f a.1) :=
  ⟨fun h => Gear.low_prod h hy,fun C a => disp_left x y C (a ∘ f)⟩

lemma right (y : State G Y) (g : Y → R) (hx : LowAll x 0) :
    Flow y g (x ⊗ₑ y) (fun a => g a.2) :=
  ⟨Gear.low_prod hx,fun C a => disp_right x y C (a ∘ g)⟩

variable [Split G]

omit [Gear] [Control G] [Split G] in
private lemma of_test (p : X → Y)
    (h : ∀ (C : AL) (m : Y → C) (w), tailDisp y C m w ≤ tailDisp x C (m ∘ p) w)
    (g : Y → R) : Flow x (g ∘ p) y g := by
  refine ⟨fun l C m => ?_,fun C a => h C (a ∘ g)⟩
  let q := Em.c G C 0
  have i : Sees q y m := sees_iff.mpr
    (le_antisymm ((h C m q.state).trans_eq (sees_low l ..).zero) (miss_nonneg ..))
  exact i

lemma fst (z : State G (X.prod Y)) (f : X → R) :
    Flow z (fun a => f a.1) (grade z).1 f :=
  of_test (x := z) (y := (grade z).1) Prod.fst (Gear.test_fst z) f

lemma snd (z : State G (X.prod Y)) (g : Y → R) :
    Flow z (fun a => g a.2) (grade z).2 g :=
  of_test (x := z) (y := (grade z).2) Prod.snd (Gear.test_snd z) g

end Flow

lemma maintains_promote [Gear] [Control G] [Split G] (r : Em G A) (x : State G X) (f : X → A) :
    Maintains (promote r x f) x := by
  let e := (shear A (⟨f,trivial⟩ : Map X A.lab)).symm.trans (.swap ..)
  have h := (Flow.gate (x ⊗ₑ r.state) e Prod.snd).trans (Flow.snd (joined r x f) id)
  exact fun C m z => (h.disp C m z).trans (Flow.disp_left x r.state C m z)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
