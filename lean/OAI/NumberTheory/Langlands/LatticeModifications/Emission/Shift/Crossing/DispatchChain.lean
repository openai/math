module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Delivery

/-!
# Dispatch composition along a chain
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission
open Supply Travel _root_.CategoryTheory Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J}
  {S : Theme I} {T : Theme J} {β : TempoBand U} {γ : TempoBand V}
  {A : S.Patch} {B : T.Patch} {c g F : Face} {i j : S.Pad U}

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {D : Depot K}
  {x : Years K S} {y : Years K T}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}

namespace Shift.Crossing

variable {L : Type} {W : UFrame L} {Z : Theme L} {z : Years K Z} {p' : z.Buttons}
    {b : U.Branch V} {u : V.Branch W} {C : Z.Patch} {o : Z.Pad W}
    {k : Shift x b y} {k' : Shift y u z} {m : Shift x (b.trans u) z}
    {r t : Face → ℝ} {v : ℝ}
    [Theme.GrowLaw] [CableKit]

lemma chain (h : k.Crossing β γ p q s A B g F r) {j : T.Pad V}
    (h' : k'.Crossing γ ⊤ q p' s B C g F t) (ch : k.Chains k' m)
    (l : D.Law) (hi : OnRamp b β γ A g F i)
    (hj : OnRamp u γ ⊤ B g F j) (ho : C.Apt g F o)
    (ti : i.tempo.roll b ≤ j.tempo) (tj : j.tempo.roll u ≤ o.tempo)
    (hm : m.Delivers p p' s C g F i o v) :
    D.dispatch k B g F i j ≫ D.dispatch k' C g F j o =
      D.dispatch m C g F i o := by
  have d := h.delivers hi hj.fits ti
  have a := d.board
  have w : OnRamp u γ ⊤ B g F (i.roll b (k.board B i)) :=
    ⟨a.fits hi, (γ.valid hi.time).play _⟩
  rw [d.eq l a, Category.assoc, (h'.channel l.toBasicLaw).src w hj ti ho tj]
  exact Delivers.pre l ch (d.air a)
    (h'.delivers w ho ((Tempo.roll_mono u ti).trans tj)) hm

end Shift.Crossing
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
