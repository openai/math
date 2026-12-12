module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.GeneratorFamilies
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Balanced products

A product of wires, with arbitrary row index equivalence, is
exactly a bijection tensor to all ports (with zero payment).
Indeed `legEquivOn` regroups the ports by sites. Bit count
compatibility is stated as format compatibility: the cardinal
at each site, so d^n for n digits of radix d there.

As in Conjecture.Template.Repeat.Labelled.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation
open GHZ (Tile)

structure Labelled {X : Type} (p : Tile X) : Prop where
  label : ∃ e : X ≃ p.gen.portLayout.port, p.gen.mat = probe e
  pay : p.pay = 0

def color (m : PortLayout) (y : ℝ) := Nat.card (m.net.Leg y)
abbrev colors {X : Type} (p : Tile X) := color p.gen.portLayout

variable {ι : Type} {m : ValuedScale ι} {X : Safe m}

def Track.Colored (x : Track X) : Prop := ∀ i, Labelled (x.tile i)

structure Matched (x y : Track X) : Prop where
  left : x.Colored
  right : y.Colored
  colors_eq (i) : colors (x.tile i) = colors (y.tile i)

open Tensor

private lemma color_eq {A : Type} (g : PortLayout) (y : ℝ) {f : g.port → A}
    (hf : Function.Surjective f) (h : ∀ x z, g.net.rel y x z ↔ f x = f z) :
    color g y = Nat.card A := by
  rw [← Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf),
    show Setoid.ker f = g.net.setoid y from Setoid.ext fun x z => (h x z).symm]
  rfl

lemma color_prod (g h : PortLayout) (y : ℝ) :
    color (g.prod h) y = color g y * color h y := by
  unfold color
  rw [← Nat.card_prod]
  apply color_eq (f := Prod.map (g.net.coord y) (h.net.coord y))
  · exact (g.net.coord_surjective y).prodMap (h.net.coord_surjective y)
  · rintro ⟨_,_⟩ ⟨_,_⟩; simp; rfl

lemma color_atom (A : Type) [Fintype A] [Nonempty A] (b y : ℝ) :
    color (.atom b A) y = if y = b then Fintype.card A else 1 := by
  split
  · next h =>
      rw [← Nat.card_eq_fintype_card]
      apply color_eq _ _ Function.surjective_id
      exact fun _ _ => ⟨fun e => e h, fun j _ => j⟩
  · next h =>
      rw [← Nat.card_unique (α := Unit)]
      exact color_eq _ _ (f := fun _ => ()) (fun _ => ⟨Classical.ofNonempty,rfl⟩)
        fun _ _ => ⟨fun _ => rfl, fun _ k => (h k).elim⟩

lemma local_of_color {g h : PortLayout} (e : color g = color h) :
    ∃ l : g.port ≃ h.port, g.net.Local h.net l := by
  let l (y : ℝ) : g.net.Leg y ≃ h.net.Leg y :=
    Classical.choice (Finite.card_eq.mp (congrFun e y))
  refine ⟨g.net.legEquiv.trans ((Equiv.piCongrRight l).trans h.net.legEquiv.symm),
    fun y _ _ p => h.net.local_legEquiv.symm y ?_⟩
  exact fun z k => congrArg (l z) (g.net.local_legEquiv y p z k)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
