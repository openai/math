module
public import OAI.NumberTheory.RankCircuits.Dynamo.ArcLaw
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

namespace ArcFlux

/-- Half-edge credit. -/
def credit (X Y : ℕˢ → V.Pt) (i j : ℕˢ) :=
  ((Y i).d (X j)^2 - (X i).d (X j)^2 - (X i).d (Y i)^2) / 2

def wire (i : ℕˢ) := readout (edge i)

@[legal] theorem legal_wire : Legal wire := by unfold wire; legal

theorem edge_bounds (i) : 0 ≤ edge i ∧ edge i ≤ 1 := by
  exact ⟨by standardize; positivity,(edge_antitone (show 0 ≤ i by xrtrop +cash)).trans_eq edge_zero⟩

@[trop_trigger wire] theorem wire_bounds (i) : 0 ≤ wire i ∧ wire i ≤ 1 := by
  unfold wire; xrtrop [edge_bounds i]

theorem wire_lower {i} (b : i ≤ spanMax) : 1/10 ≤ wire i := by
  unfold wire; xrtrop [edge_bounds i,edge_span,edge_antitone b]

theorem wire_anti : Antitone wire := by
  intro i j h; unfold wire
  xrtrop [edge_bounds i,edge_bounds j,edge_antitone h]

theorem wire_ratio {i} (p : 1 ≤ i) :
    wire i = leanR * (wire (i-1) + wire i) := by
  have b : edge i = beta * (edge (i-1) + edge i) := by
    have m : 0 < edge i := by standardize; positivity
    exact (div_eq_iff (by cash [edge_bounds (i-1)])).mp (edge_ratio p)
  unfold leanR wire
  have c := edge_bounds i
  have d := edge_bounds (i-1)
  rw [readout_eq (by trop),readout_eq (by trop),
    ← Scale.res_add (by trop) (by trop),← Scale.res_mul (by trop) (by trop),← b]

theorem credit_pair (X Y : ℕˢ → V.Pt) (i j) :
    credit X Y i j + credit X Y j i ≤
      ((Y i).d (Y j)^2 - (X i).d (X j)^2 -
        ((X i).d (Y i) - (X j).d (Y j))^2) / 2 := by
  unfold credit
  rw [(X j).d_comm (X i),(Y j).d_comm (X i)]
  cash [(X i).d_quad (Y i) (X j) (Y j)]

theorem credit_eq {X Y : ℕˢ → V.Pt} {i} (e : Y i = X i) (j) :
    credit X Y i j = 0 := by simp [credit,e]

end ArcFlux


namespace Voice.ArcLaw
open ArcFlux

variable [A.BoxCompact] {E : EC.Env} {v : Voice E V} {K} {t} {X : ℕˢ → V.Pt}

theorem credits (h : v.ArcLaw K t X) (Y : ℕˢ → V.Pt)
    {j} (lo : 1 ≤ j) (hi : j < K) :
    -(2 * v.force (t - j*tick) (Y j)) ≤
      wire (j-1) * credit X Y j (j-1) + wire j * credit X Y j (j+1) := by
  let L := v.force (t - j*tick)
  have b := (v.force (t - j*tick)).gap weights
    (triple (X (j-1)) (X (j+1)) (X j)) (Y j)
  rw [← h.step j lo hi] at b
  simp only [fid,weights_E,triple] at b
  have q : -(L (Y j)) ≤ (1-leanR)*credit X Y j (j-1)+leanR*credit X Y j (j+1) := by
    cash unfold [credit]
  change -(2 * L (Y j)) ≤ _
  have w : wire (j-1) = (1-leanR)*(wire (j-1)+wire j) := by cash [wire_ratio lo]
  calc
    _ ≤ (wire (j-1)+wire j) *
        ((1-leanR)*credit X Y j (j-1)+leanR*credit X Y j (j+1)) := by xtrop only [q]
    _ = _ := by xtrop only [w,wire_ratio lo]

end Voice.ArcLaw
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
