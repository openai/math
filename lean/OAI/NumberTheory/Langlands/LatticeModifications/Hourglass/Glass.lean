module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Lens
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Contract

/-!
# Physical fastest comparison, local contract

* Belts available.
* Cells and joins admissible; directions allow transition maps
  from actual book increments (even signed).
* At Years: ranks and insertion estimates simultaneously.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Supply Vacuum Dust Easel Filter

/-- Geometry to use each chart (all costs). -/
structure Frame (S : Scheme) (d : Draft) (T : Tray) (R : ℝ) (b : Belt) (β χ : Badge)
    (A M : Tokens) : Prop where
  fits : (wide S d b A M).Fits T.badges
  left : Join (start S d A M) (push b) (wide S d b A M)
  right : ∀ j, Join (beaded S d b β A j) (pull S d b β M j) (wide S d b A M)
  shift {A' D} : Case S d T R b β χ A' M → CatWords A D A' →
    Join (start S d A M) (S.cell d D) (start S d A' M) ∧
    Join (wide S d b A M) (S.cell d D) (wide S d b A' M) ∧
    ∀ j, Join (beaded S d b β A j) (S.cell d D) (beaded S d b β A' j)

section

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]

def YearScan (S : Scheme) (D : Deck U) (t : Tempo U)
    (r : I → RateCard) (c : ∀ i, Cost (N i)) (w : ∀ i, Weave (N i) Badge)
    (vol : (Col → ℝ) → ℝ) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ i in U.f,
    Scan S (t.design.seq i) (D.tray i) R (w i) (r i) (c i) vol ε

end

class Rim : Prop where
  actual {S : Scheme} {d : Draft} {T : Tray} {A : Tokens} : A ⊆ T.kit.tokens →
    S.base d A ⊆ actual S d T
  pos {S d T b β} : Slack S d T b β → 0 < b.n
  frame {S d T R b β χ A M} : Scheme.Legible S d T → Case S d T R b β χ A M →
    Frame S d T R b β χ A M
  rich {I : Type} {U : UFrame I} {S : Scheme} {D : Deck U} {t : Tempo U} :
    S.Choir D t → ∀ᶠ i in U.f, Rich S (t.design.seq i) (D.tray i)

class Sands : Prop extends Rim where
  scan {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
      {S : Scheme} {D : Deck U} {t : Tempo U}
      {r : I → RateCard} {c : ∀ i, Cost (N i)}
      {w : ∀ i, Weave (N i) Badge} {vol : (Col → ℝ) → ℝ} :
    S.Primed D t r c w vol → YearScan S D t r c w vol

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
