module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Weight
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Memo
import OAI.NumberTheory.Langlands.LatticeModifications.VendorCurrency

/-!
# Inclining a weight label
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter LatticeModifications
open scoped Ac

open Supply Podium

lemma Podium.locus_eq {T T' : Tray} (n : T'.Names) (s : T ⊆ T') {A}
    (a : A ⊆ T.kit.tokens) : locus T A = locus T' A := by
  unfold locus
  rw [← Tray.base_eq n s a]
  have m := n.mono s
  exact Badges.withZoom_congr fun _ i => Lander.zoom_eq m n s (m.base_sub a i)

namespace Issuer

variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {d : Podium B} {g : Foundry B S} {w : Size}
variable {s : g.Shop}
attribute [local instance] minusQ
variable {i : Issuer d} {r r' : (Backdrop.script S B i.sys).Record}

omit [Wires.ExtensionKit] [GenericKit] in
private lemma aux {C : Ac} [Abel C] {X Y X' Y' : C} {f : Mor X Y} {g : Mor X' Y'}
    {a : Sb X} {a' : Sb X'} (e : ArrowEq f g) (h : a ≍ a') :
    f.push a ≍ g.push a' := by
  cases e
  cases h
  rfl

lemma relabel [Dust.ChartKit] (h : (i.costume s).Ready) (hr : r.Sound)
    (hr' : r'.Sound) (e : r'.Enlarges r) (u : Weight d g w)
    {A} (a : A ⊆ r.tray.kit.tokens) (p : A.Plain) :
    i.stamp s r u A ≍ i.stamp s r' u A := by
  apply aux
  · exact (h.bill_agrees hr hr' e a p).map _
  · rw [locus_eq hr'.names e.sub a]

end Issuer
end OAI.NumberTheory.Langlands.LatticeModifications.Place
