module

public import OAI.NumberTheory.Langlands.Fock.Slots.SlotGeometry
public import OAI.NumberTheory.Langlands.DG.AnchorStack
public import OAI.NumberTheory.Langlands.DG.AnchorSpot
public import OAI.NumberTheory.Langlands.DG.StableDiag

/-! Categories over slot shapes, and splitting off a slot. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.DG

open _root_.OAI.NumberTheory.Langlands.DG.Shape

variable {A B C : DGCat.{0}} {I J K : Shape}

theorem StrictIso.equal {e f : StrictIso A B} (h : e.hom = f.hom) : e = f := by
  have k : e.inv = f.inv := by
    apply e.comp_cancel
    rw [e.right, h, f.right]
  cases e; cases f
  cases h; cases k; rfl

theorem Anchor.top_eq {a : Anchor B I A} {b : Anchor C J B} {c : Anchor C K A}
    (e : CutK J I K) (h : Stack a b c e.hom) :
    top a c e = b := by
  apply StrictIso.equal
  apply (a.expand J).comp_cancel
  apply (e.pull A).comp_cancel
  exact (stack_top a c e).eq.symm.trans h.eq

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.Fock.Slots

open DG DG.Shape Probe

variable (R : DG.Shape) (A : DGCat.{0}) {s t u v : Finset ℕ} {i j : ℕ}

structure Rooting (s : Finset ℕ) where
  cat : DGCat.{0}
  root : Anchor cat (plane R s) A
  stable : Stable A → Stable cat

@[instance_reducible]
def rooting (s) : Rooting R A s :=
  Nat.casesOn (motive := fun n => s.card = n → Rooting R A s) s.card
    (fun h => (Finset.card_eq_zero.mp h).symm ▸
      (⟨A, Anchor.one A, id⟩ : Rooting R A ∅))
    (fun _ _ => ⟨_, Anchor.std _ _, fun _ => inferInstance⟩)
    rfl

/-- At the empty floor this is literally `A`; on a singleton it is `R ⤇ A`. -/
@[instance_reducible]
def room (s) := (rooting R A s).cat

theorem room_empty : room R A ∅ = A := rfl
theorem room_singleton (i) : room R A {i} = (R ⤇ A) := rfl

instance [h : Stable A] : Stable (room R A s) := (rooting R A s).stable h

@[instance_reducible]
def root (s) : Anchor (room R A s) (plane R s) A := (rooting R A s).root

theorem root_empty : root R A ∅ = Anchor.one A := rfl
theorem root_singleton (i) : root R A {i} = Anchor.std R A := rfl

/-- Expose a trailing marked slot as an inner diagram category. -/
def marked (e : Step s i t) : Anchor (room R A t) (plane R s) (R ⤇ A) :=
  Anchor.top (Anchor.std R A) (root R A t) (tailK R e)

theorem stack_marked (e : Step s i t) :
    Anchor.Stack (Anchor.std R A) (marked R A e) (root R A t) (back R e) :=
  Anchor.stack_top ..

theorem marked_fresh (i) : marked R A (fresh i) = Anchor.one (R ⤇ A) := by
  refine Anchor.top_eq (tailK R (fresh i)) ?_
  change Anchor.Stack _ _ _ (back R _)
  rw [back_fresh]
  exact Anchor.stack_one_top (Anchor.std R A)

/-- Expose a slot as an outer diagram category. -/
def exposeAt (e : Step s i t) : Anchor (room R A t) R (room R A s) :=
  Anchor.top (root R A s) (root R A t) (headK R e)

theorem stack_exposeAt (e : Step s i t) :
    Anchor.Stack (root R A s) (exposeAt R A e) (root R A t) (fore R e) :=
  Anchor.stack_top ..

theorem expose_fresh (i) : exposeAt R A (fresh i) = Anchor.std R A := by
  refine Anchor.top_eq (headK R (fresh i)) ?_
  change Anchor.Stack _ _ _ (fore R _)
  rw [fore_fresh]
  exact Anchor.stack_one_base (Anchor.std R A)

/-- Slot evaluation. -/
def tap (e : Step s i t) (x : R.Obj) : Strict (room R A t) (room R A s) :=
  (root R A s).res (root R A t) (insertK e x)

theorem tap_pin (e : Step s i t) (x : R.Obj) :
    tap R A e x = (exposeAt R A e).pin x := by
  rw [← Anchor.res_pin]
  refine (Anchor.stack_one_top _).res_comp (stack_exposeAt R A e) ?_
  rw [Splines, Slide, insert_fore]
  exact (Hom.tensor_inr (one.atVertex x) (𝟙ₖ (plane R s)) one.v).symm

theorem tap_fresh (i) (x : R.Obj) : tap R A (fresh i) x = vert A x := by
  rw [tap_pin, expose_fresh]
  exact Anchor.pin_std

variable (a : Step s i t) (b : Step t j v) (c : Step u i v) (d : Step s j u)

theorem tap_swap (x y : R.Obj) :
    (tap R A a x).comp (tap R A b y) =
      (tap R A d y).comp (tap R A c x) := by
  unfold tap
  rw [← Anchor.comp_res, ← Anchor.comp_res, insert_swap a b c d]

theorem tap_marked (y : R.Obj) :
    tap R A b y = (marked R A a).res (marked R A c) (insertK d y) :=
  (stack_marked R A a).res_comp (stack_marked R A c) (splines_step a b c d y)

end OAI.NumberTheory.Langlands.Fock.Slots
