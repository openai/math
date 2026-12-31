module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Transom
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Ears
public import OAI.NumberTheory.Langlands.LatticeModifications.Console.BudgetAPI

/-!
# Tests on an annual album
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

/-- Annual screens, with output mover. -/
structure Album (_U : UFrame I) (v : Viewer M) where
  s : ∀ i, Console.Screen (M.R i) (v.lamp i).eye
  move : ∀ i, (M.bench i).S.Move
  t : ∀ i, Transom (v.lamp i).eye (move i)

abbrev LampYear (v : Viewer M) := fun i => (v.lamp i).H
abbrev Post (M : Machine I) := PIT.Batch M.N

abbrev Link (v : Viewer M) (x y : Post M) :=
  ∀ i, Mat (M.R i) (v.lamp i).eye.active (x i) (y i)

/-- Raw readout at output. -/
abbrev peek (U : UFrame I) (v : Viewer M) (x : Post M) : Month U (LampYear v) :=
  ⟨fun i => (v.lamp i).eye.eval ((x i).val (M.R i))⟩

abbrev fire (U : UFrame I) {x y : Post M} (f : Link v x y) : peek U v x ⟶ peek U v y :=
  jot _ _ fun i => (f i).eval

namespace Album

variable (a : Album U v)

abbrev Hearts := fun i => (a.s i).H

/-- Moved test. -/
abbrev look (y : Post M) : Test a.Hearts (LampYear v) :=
  fun i => lens (a.s i) (a.t i) (y i)

/-- Unmoved test. -/
abbrev base (y : Post M) : Test a.Hearts (LampYear v) :=
  fun i => (a.s i).E (y i)

abbrev Staked (y : Post M) := Console.Staked U a.s y

theorem paid {y} (h : a.Staked y) : Paid U (a.look y) := by
  obtain ⟨C,h⟩ := h.paid
  exact ⟨C,h.mono fun i k => ⟨lens_exact ..,fun X => (lens_len ..).le.trans (k X)⟩⟩

theorem paid_base {y} (h : a.Staked y) : Paid U (a.base y) :=
  let ⟨_,k⟩ := h.paid
  ⟨_,k.mono fun i r => ⟨(a.s i).exact _,r⟩⟩

abbrev page (x : Post M) : Month U a.Hearts :=
  ⟨fun i => (a.s i).j (x i)⟩

abbrev draw {x y : Post M} (f : Link v x y) : a.page x ⟶ a.page y :=
  jot _ _ fun i => (a.s i).j.map (f i)

lemma ink_draw {x y} (f : Link v x y) :
    ∀ᶠ i in U.f, ink (a.draw f) i = (a.s i).j.map (f i) :=
  ink_jot ..

variable {α β : Type} {x : α → Post M} {y : β → Post M}

abbrev Tight (x : α → Post M) (y : β → Post M) :=
  Console.Tight U a.s x y

def Displays (x : α → Post M) (X : Entries a.Hearts) : Prop :=
  ∃ j, (a.page (x j)).val = X

lemma light (h : a.Tight x y) (j) : Light (a.page (x j)) :=
  h.bound j

lemma sharp (h : a.Tight x y) :
    Sharp U (fun j => a.look (y j)) (a.Displays x) := by
  classical
  intro ε he S s
  choose f g using fun X : S => s X.val X.property
  obtain ⟨t,r,p,k⟩ := h.tail (Finset.univ.image f) he
  let b : Basket β := ⟨t,r,fun j _ => p j⟩
  have same (i X) :
      b.toll (fun j => a.look (y j)) i X =
      b.toll (fun j => a.base (y j)) i X :=
    congrArg (b.fee _) (funext fun _ => lens_len ..)
  refine ⟨b,k.mono fun i z X => (z.1 X).trans_eq (same i X).symm, ?_⟩
  intro X hx
  let w : S := ⟨X,hx⟩
  have m := Finset.mem_image_of_mem f (Finset.mem_univ w)
  have e : (a.page (x (f w))).val = X := g w
  filter_upwards [k] with i z
  rw [same, ← e]
  exact z.2 _ m

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
