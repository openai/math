module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsNeutral
public import OAI.NumberTheory.Langlands.AG.EOCharge
public import OAI.NumberTheory.Langlands.AG.Bank

/-!
# WK representatives and their pullbacks, without auxiliary spaces
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space

open palette

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {w : List (Step n E)}

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowCharge k]

/-- An equivariant WK representative with exact calibration via a Wrap. -/
structure Wick (L : SlotLevel w) (a : Op (L.spine p k σ)) where
  colorable : Colorable (L.spine p k σ)
  wrap : Wrap (L.spine p k σ)
  wick : WK (L.cape p k σ Unit) (L.tray p k σ Unit).gd.steps
  exact : EO.op (EO.charge wick) = wrap.focus a

def Wick.pull {L : SlotLevel w} {a : Op (L.spine p k σ)} (d : Wick L a)
    {Y Z : Space k} {q : Z ⟶ Y} {u v} (sq : IsPullback v q (L.spine p k σ) u) :
    WK (cap q Unit) :=
  WK.pull (bank d.colorable sq Unit) (cap_bank d.colorable sq Unit).subset (WK.forget d.wick)

variable (p k n E σ) in
structure BareLantern : Prop where
  lit {w : List (Step n E)} (neutral : Neutral σ w) (L : SlotLevel w)
    (a : Op (L.spine p k σ)) : Nonempty (Wick L a)
  charge_unique {w w' : List (Step n E)} {L : SlotLevel w} {L' : SlotLevel w'}
    {a : Op (L.spine p k σ)} {a' : Op (L'.spine p k σ)}
    (d : Wick L a) (d' : Wick L' a')
    {Y Z : Space k} {q : Z ⟶ Y} {u v u' v'}
    (sq : IsPullback v q (L.spine p k σ) u) (sq' : IsPullback v' q (L'.spine p k σ) u') :
    charge (locus.incl (cap q Unit)) _ (d.pull sq) = charge (locus.incl _) _ (d'.pull sq') →
      a.base sq = a'.base sq'

lemma BareLantern.pull_unique (b : BareLantern p k n E σ)
    {w w' : List (Step n E)} {L : SlotLevel w} {L' : SlotLevel w'}
    {a : Op (L.spine p k σ)} {a' : Op (L'.spine p k σ)}
    (d : Wick L a) (d' : Wick L' a')
    {Y Z : Space k} {q : Z ⟶ Y} {u v u' v'}
    (sq : IsPullback v q (L.spine p k σ) u) (sq' : IsPullback v' q (L'.spine p k σ) u') :
    d.pull sq = d'.pull sq' → a.base sq = a'.base sq' := fun h =>
  b.charge_unique d d' sq sq' (congrArg _ h)

end OAI.NumberTheory.Langlands.LatticeModifications
