module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

/-! Internal interfaces for the podium proof. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
open Lab DG _root_.CategoryTheory Filter Topology

variable {C : DGCat.{0}} {I : Type} {V : Podium}

/-- Categorical output of zooming. One common rigid source and apex
representatives, on which fares vary with the horizontal parameter. -/
structure Picture (V : Podium) (C : DGCat.{0}) (I : Type) where
  R : DGCat.{0}
  [stable : Stable R]
  seed : Enh C R
  price : ℂ → Price R.triCat
  rep : R.Obj → I → V.C.Obj

attribute [instance] Picture.stable

variable (P : Picture V C I)

/-- Flash at a fixed evaluation and price. E will be an ultrapower. -/
def Picture.Flash (l : Filter I) (K : Key) [Stable C]
    (G : Enh C V.C) (q : V.Slot) (z : ℂ) : Prop :=
  ∃ (E : DGCat.{0}) (_ : Stable E) (H : Price E.triCat)
    (F : Enh P.R E) (D : Enh q.D E),
    H.Complete ∧
    (q.price z).Display H D.h ∧
    DMap.mk P.seed ≫ DMap.mk F = DMap.mk G ≫ DMap.mk q.eval ≫ DMap.mk D ∧
    (∀ r, q.a / z.im ≤ r →
      (P.price (K.source q.a q.b z)).FixedWidth H F.h K.d q.a
        (K.bound r * (q.a / z.im)^K.γ) (K.bound r * (q.a / z.im))) ∧
    (∀ X x, (F.ob X ≅ D.ob x) →
      Tendsto (fun i => (q.price z).fare (q.eval.ob (P.rep X i))) l
        (𝓝 ((q.price z).fare x)) ∧
      (z = Complex.I →
        Tendsto (fun i => q.bill (q.eval.ob (P.rep X i))) l (𝓝 (q.bill x))))

structure Picture.Clear (l : Filter I) (K : Key) (vol : ℝ) [Stable C]
    (G : Enh C V.C) (f : Hear C) : Prop where
  complete (z : ℂ) : 0 < z.im → (P.price z).Complete
  reads (z : ℂ) : 0 < z.im → ∀ X,
    (P.price z).fare (P.seed.ob X) = vol • f z X
  flash (q : V.Slot) : q.Sound K → ∀ z : ℂ, 0 < z.im →
    P.Flash l K G q z

/-! Numerical output of apex computation, prior to polynomial finish. -/

/-- Rates on raw fares (not yet normalized). -/
structure Width (K : Key) (a y : ℝ) (f g : Fare) : Prop where
  ge (p) : f.Ge p → g.Ge p
  low (r) : a / y ≤ r → ∀ p, f.Low p → g.Low (p + K.bound r * (a/y)^K.γ)
  charge (r) : a / y ≤ r →
    ‖g.Z - (a^K.d : ℝ) * f.Z‖ ≤ a^K.d * (K.bound r * (a/y)) * f.m
  mass (r) : a / y ≤ r →
    g.m ≤ a^K.d * (1 + K.bound r * (a/y)^K.γ) * f.m

/-- On representatives w (of a rigid source apex), bills and fares
have ultralimits compatible with a target apex at the slot, plus
we have width control there. -/
structure Reads (l : Filter I) (K : Key) (vol : ℝ) (inp : ℂ → Fare)
    (w : I → V.C.Obj) (q : V.Slot) (x : q.D.Obj) : Prop where
  fare (z : ℂ) : 0 < z.im →
    Tendsto (fun i => (q.price z).fare (q.eval.ob (w i))) l (𝓝 ((q.price z).fare x))
  bill : Tendsto (fun i => q.bill (q.eval.ob (w i))) l (𝓝 (q.bill x))
  width (z : ℂ) : 0 < z.im →
    Width K q.a z.im (vol • inp (K.source q.a q.b z)) ((q.price z).fare x)

def Readout (l : Filter I) (K : Key) (vol : ℝ) (inp : ℂ → Fare)
    (w : I → V.C.Obj) (X : Diag seq V.C) : Prop :=
  ∀ q : V.Slot, q.Sound K → ∃ Y, ∃ u : q.eval.comp X ⟶ Y,
    (q.price Complex.I).SRC u ∧ Reads l K vol inp w q (Y.ob 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
