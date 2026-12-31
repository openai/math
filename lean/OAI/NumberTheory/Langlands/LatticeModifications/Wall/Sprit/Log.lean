module

public import OAI.NumberTheory.Langlands.Skysail
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
public import OAI.NumberTheory.Langlands.AG.Polish
public import OAI.NumberTheory.Langlands.AG.GD.WhiskerLine
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Vol.Setup

/-!
# The raw direction-bundle degree
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit

open AG Space _root_.CategoryTheory GD DirSpace Filter MeasureTheory

variable {R : Roster} {S : Shape R}
/-- Direction fibre dimension (requires positive panel dimensions). -/
def extra (S : Shape R) : ℕ := ∑ i, (S.panelDim i - 1)

/-- Direction total space: actual product in atlas coordinates (after perfection). -/
abbrev total (S : Shape R) (l : ℕ) := S.atlas l ×ₛ S.sailSpace

/-- Level-one action on directions, compatible with the tautological
comparison to the direction bundle of the panel (co)tangents. -/
structure Wind (S : Shape R) where
  act : (S.gd 1).Action (prod.fst (Y := S.sailSpace))
  agrees : act.Equivariant (DirSpace.action S.shoots) (refl _) S.showTree

namespace Wind

/-- Hyperplane sum at level one. -/
def axes (W : Wind S) (g : S.Panel → ℝ) : W.act.gd.lineR :=
  linePull W.agrees.map (∑ i, g i • EPicR.cls (eO1 S.shoots i))

variable (W : Wind S) {l : ℕ} (h : (1 : ℕ∞) ≤ l)

/-- The whiskered action at level l. -/
abbrev high : (S.gd l).Action (prod.fst (Y := S.sailSpace)) :=
  W.act.whisker (S.forgetMap h)

/-- Price plus weighted sum of tautological quotient classes.
The first argument is the horizontal price (prior to applying any leg sign). -/
def fee (p g : S.Panel → ℝ) : (W.high h).gd.lineR :=
  linePull (W.high h).map (linePull (S.forgetMap h) (S.widthPrice p)) +
    W.act.lineWhisker (S.forgetMap h) (W.axes g)

end Wind

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

/-- Fibre class after perfection. Used when `BEquiv S.sailProj`. -/
abbrev fibre (S : Shape R) : AbsOp S.sailSpace :=
  polishOp R.p (toPt (DirSpace S.sailForms))

abbrev cargo (S : Shape R) : Payload R.k :=
  ⟨S.sailSpace, extra S, fibre S⟩

def Wind.pier (W : Wind S) {l : ℕ} (h : (1 : ℕ∞) ≤ l) : (cargo S).Pier S l :=
  ⟨total S l, (W.high h).gd, prod.fst, (W.high h).map, prod.snd⟩

variable [ChartChow R.k] [Good (pt R.k)]

def Wind.rate (W : Wind S) {l : ℕ} (h : (1 : ℕ∞) ≤ l) (p g : S.Panel → ℝ) : ℝ :=
  (W.pier h).nominal (W.fee h p g)

/-- Abstract calibration identity at a function of horizontal widths
and of direction coordinates. Includes continuity in direction variables. -/
def Measures (rate : (S.Panel → ℝ) → (S.Panel → ℝ) → ℝ) : Prop :=
  (∀ p, Continuous (rate p)) ∧
    ∀ {ι : Type} [Fintype ι] (c : ClockData ι) (e : c.Panel ≃ S.Panel),
      (∀ i, c.dim i = S.panelDim (e i)) →
      ∀ (p : S.Panel → ℝ) {v : S.Panel → ℝ}, (∀ i, 0 < v i) → ∀ {j : ℝ}, 0 ≤ j →
        (∫ g in Vol.region v j, rate p g) =
          c.contact (v ∘ e) ((S.signed p) ∘ e) j

structure Voyage (S : Shape R) : Prop where
  rank : ∀ i, (S.sailForms i).HasRank (S.panelDim i)
  flat : BFlat (toPt (DirSpace S.sailForms)) (extra S)
  proj : BEquiv S.sailProj
  valid : (cargo S).Valid
  hasWind : Nonempty (Wind S)
  often : ∃ r, Measures (S := S) r ∧ ∀ᶠ l : ℕ in atTop, ∃ h : (1 : ℕ∞) ≤ l, ∀ W : Wind S,
    (W.pier h).Valid ∧
    (W.high h).gd.Tiled ∧
    (W.high h).gd.TileBase ∧
    W.rate h = r

class LogAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)] : Prop where
  voyage (S : Shape R) : S.RankOne → (∀ i, 0 < S.panelDim i) → Voyage S

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sprit
