module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.PeakBody.PeakSkiff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Glider
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bare
public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs

/-!
# Nominal peak calibration
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

namespace Fan.Glider
variable {f : Fan S} (K : f.Glider) {l : ℕ}

abbrev pier (h : (1 : ℕ∞) ≤ l) : f.payload.Pier S l where
  space := S.atlas l ×ₛ f.land
  gd := (K.sky (S.forgetMap h)).gd
  base := Space.prod.fst
  actor := (K.sky (S.forgetMap h)).map
  view := Space.prod.snd

abbrev xi (h : (1 : ℕ∞) ≤ l) : EPicR (K.pier h).gd :=
  K.tip (S.forgetMap h)

lemma pier_valid (h : (1 : ℕ∞) ≤ l) : (K.pier h).Valid where
  rect := Space.prod.isPullback ..
  cart := .action _

variable {K}

lemma Valid.readout (h : K.Valid) {A : Ordnance S} (X : A.PeakBody f) (d : X.Dorsal) :
    ∃ a : X.skiff.Readout (K.pier X.level), EPicR.pull a.actor (K.xi X.level) = X.P.xi := by
  obtain ⟨V, va, vp⟩ :=
    h.lift_self (S.forgetMap X.level) X d X.farm.special.baseMap
      (X.farm.special.lowMap_arr X.level).symm
  exact ⟨⟨_, V, rfl, va, rfl⟩, vp⟩


end Fan.Glider

variable [ChartChow R.k] [Good (Space.pt R.k)]

/-- Nominal peak mass formula. -/
def Fan.Glider.Calibrated {f : Fan S} (K : f.Glider) : Prop :=
  ∀ {l : ℕ} (h : S.Fits 1 l) (_ : S.RankOne) (_ : ∀ i, 0 < S.panelDim i)
    (_ : (S.gd l).Tiled) {Leg : Type} [Fintype Leg]
    (c : ClockData Leg) (e : c.Panel ≃ S.Panel) (_ : ∀ i, c.dim i = S.panelDim (e i))
    (w) {j : ℝ}, 0 ≤ j →
      (K.pier h.le).nominal ((K.pier h.le).hrz h.le w + j • K.xi h.le) =
        c.contact (f.speed ∘ e) (S.signed w ∘ e) j

class Shape.PeakAPI (S : Shape R) : Prop where
  calibrated (f : Fan S) : ∃ K : f.Glider, K.Valid ∧ K.Calibrated

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
