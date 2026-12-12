module

public import OAI.Yamabe.TorusCap.Chambers.Basic
public import OAI.Yamabe.TorusCap.Slope

/-!
# Label sets

Selected axial labels (logarithms in turns) for the corner fillings of multiplicities
2 and `8*k+3`. We distinguish one "active" label in each case. See `LabelFacts` for
weight properties and `LabelRoots` for the power and conjugacy properties.
-/

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

def active₂ : TorusAngles := ![1 / 4, 1 / 4, 1 / 4, 0]

/-- Auxiliary labels to use as leaves of the transport protocol.

The weight condition ensures the square is the required central sign in the
effective group. The simple-factor condition excludes the entire active conjugacy
class. No conjugacy normalization. -/
def inactive₂ : Set TorusAngles :=
  {t | t ∈ grid ∧ (∃ i : Fin 3, t i.castSucc ≠ 1 / 4) ∧
    ∀ w : Weight, ∃ n : ℤ, 2 * w.eval t = n + (1 / 2 : ℝ)}

def labels₂ : Set TorusAngles := insert active₂ inactive₂

/-- Our choice for representatives at the final filling: in the last two
coordinates use small angles. -/
def smallBox : Set TorusAngles :=
  {t | t ∈ alcove ∧ t 2 ≤ 1 / 4 ∧ |t 3| ≤ 1 / 4}

/-- `(1,1,1,0)/(2p)` where `p = 8*k+3`. -/
def activeNew (k : ℕ) : TorusAngles :=
  let r : ℝ := 1 / (2 * (Slope.new k).multiplicity)
  ![r, r, r, 0]

def labelsNew (k : ℕ) : Set TorusAngles :=
  {t | t ∈ smallBox ∧
    ∀ w : Weight, ∃ n : ℤ, (Slope.new k).multiplicity * w.eval t = n + (1 / 2 : ℝ)}

/-- Proposed support of the transported count as a function of final label. -/
def NonzeroChamber (t : TorusAngles) : Prop :=
  |t 3| < t 0 ∧
  t 0 + |t 3| < 2 * t 1 ∧
  t 0 + |t 3| < 1 - 2 * t 1 ∧
  t 1 - t 0 < t 2 ∧ t 2 < t 1 + t 0

open Classical in
/-- Expected coefficient of the transported count, relative to active.

Of the two live chambers, one carries a factor of two. However this chamber
has a facet at `t 2 = 0` where one must remove a flag factor, also two.
-/
def degreeCoefficient (t : TorusAngles) : ℕ :=
  if NonzeroChamber t then
    if 0 < t 2 ∧ t 2 < t 0 - t 1 then 2 else 1
  else 0

theorem smallBox_iff {t : TorusAngles} :
    t ∈ smallBox ↔
      t 0 ∈ Set.Icc 0 (1 / 2) ∧ t 1 ∈ Set.Icc 0 (1 / 2) ∧
      t 2 ∈ Set.Icc 0 (1 / 4) ∧ |t 3| ≤ 1 / 4 := by
  constructor
  · rintro ⟨⟨h, _⟩, h₂, h₃⟩
    exact ⟨h 0, h 1, ⟨(h 2).1, h₂⟩, h₃⟩
  · rintro ⟨ha, hb, hc, hd⟩
    refine ⟨⟨fun i => ?_, abs_le.mp (hd.trans (by norm_num))⟩, hc.2, hd⟩
    fin_cases i
    · exact ha
    · exact hb
    · exact ⟨hc.1, hc.2.trans (by norm_num)⟩

end Yamabe.TorusCap.Chambers

end

end

end OAI
