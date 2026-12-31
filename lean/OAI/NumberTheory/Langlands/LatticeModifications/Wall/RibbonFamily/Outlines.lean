module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Tax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Pump

/-!
Uniform estimate seams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

namespace RibbonFamily

open Layer

/-- All reservoir prices paid at some rate across the whole family. -/
def Paid {l : ℕ} (I : QIdeal (Oplus S l).space) (c : ℝ) : Prop :=
  ∀ (b : Badge S R.home) {A : Ordnance S} {F} {C : Scene S F} {t},
    A.Active C t →
    ∀ (r : Reading A.D (plain S l)) (y : C.Framed) (i) (x) (hx),
      r.Arrived t y.pilot i x →
      c * (A.reservoirBasin b.coast).stoneHeight y.strings i ≤
        bill I (b.low l) F.naturalEnv ⟨x,hx⟩

def Paints (S : Shape R) : Prop :=
  ∀ᶠ l in atTop, ∀ Z : Set (Strip S l).Pt, Border Z →
    ∀ I, Tax Z I → ∃ c > (0 : ℝ), Paid I c

def Cheap {l : ℕ} (I : QIdeal (Oplus S l).space) (r : ℝ) : Prop :=
  ∀ (b : Badge S R.home) (M : Model (plain S l) 0), M.Nice →
    ∀ d, M.Captures (bill I (b.low l)) d → M.Yielding d →
      M.farm.hrz S.principal - r • M.farm.cl d ∈ M.farm.special.gd.weak

def Margin (S : Shape R) : Prop :=
  ∀ᶠ l in atTop, ∀ Z : Set (Strip S l).Pt, Border Z →
    ∀ I, Tax Z I → ∃ r > (0 : ℝ), Cheap I r

end RibbonFamily

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
