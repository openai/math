module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Likeness
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Eyelet
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears
public import OAI.NumberTheory.Langlands.Reservoir.River.Ingot

/-!
# Two-shot lens formula

For a friendly activation at a given packet. The first pin is supplied
by positive raw evaluation via Bare response; the second by panel
attachment (including choice of oar for extending the attachment action
to arbitrary coefficients).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley

open _root_.CategoryTheory DG PIT Supply Emission Bench Reservoir

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
variable {R : River I} {x : CloudYears K S R.A} {U : UFrame I}
variable {W : Width} {F G : Face} {m : S.Records}
variable {h : Perch (x.years W) U F G m} {M : Type} {t : Trolley h M}

set_option backward.isDefEq.lazyProjDelta false

structure Launcher (moon : t.Eligible) (k : h.hedgeY.Oar)
    (L : (Eff U R.P W).Obj ⥤ h.Y.Obj) where
  lit (A : R.thread U) :
    L.obj (full U R.P W (R.ingot A)) ≅ (Stand.gen h.ey U G m).obj (Hedge.loaded (star moon) A)
  edge (A B : R.thread U) (f : Thread.Arr A B) :
    L.map (fullMap U R.P W (R.ingot A) (R.ingot B) (R.ingotMap f)) ≫ (lit B).hom =
      (lit A).hom ≫ (Stand.gen h.ey U G m).map (k.edge (star moon) A B f)

namespace Friendly

variable [GeneralizedBooleanAlgebra M]
variable {V : h.X.Obj → Prop} {n : Nick M h.X h.Y} {p : h.tX.Packet}

structure Apiece (f : t.Friendly n p) (i : h.Inlay V)
    (Γ : (h.X.full V).Obj ⥤ (Eff U R.P W).Obj) where
  pin (v) (hv : t.HotX v p) :
    Γ.obj (i.seed v) ≅ full U R.P W (R.ingot (f.cord v hv))
  moves (v w) (hv : t.HotX v p) (hw : t.HotX w p)
      (e : h.Edge v w) (g : i.seed v ⟶ i.seed w) :
    (h.X.ι V).h.map g = h.Xmove e →
    Γ.map g ≫ (pin w hw).hom =
      (pin v hv).hom ≫ fullMap U R.P W
        (R.ingot (f.cord v hv)) (R.ingot (f.cord w hw))
        (R.ingotMap (A := f.cord v hv) (B := f.cord w hw) (f.weft hv hw e))

end Friendly

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
