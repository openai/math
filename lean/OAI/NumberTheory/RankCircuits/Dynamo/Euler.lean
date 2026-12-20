module
public import OAI.NumberTheory.RankCircuits.Dynamo.Refinement

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

/-- Unary activation. -/
def curve (t : ℝˢ) := v.D.stage (.one v.row t) v.X

@[legal] theorem legal_curve : Legal v.curve := by unfold curve; legal

def neighbors (t : ℝˢ) :=
  triple (v.curve (t+tick)) (v.curve (t-tick)) (v.curve t)

/-- Local kinetic term. -/
def kin (t : ℝˢ) := fid weights (v.neighbors t)

/-- Base loss including penalty. -/
def loss (t : ℝˢ) := v.D.fire (.one v.row t)

theorem end_price (t) (Y) :
    v.force t Y = ρ spring * v.loss t Y :=
  v.D.cost_burn_apply _ (by unfold BurnOK; trop) _

private theorem curve_eq (t : ℝˢ) :
    v.curve t = v.guess (shape rounds) 2 1 t := by
  rw [guess,pred,ite_eq_left (by xrtrop +cash)]
  rfl

variable {t : ℝˢ}

private theorem close (b : |t| ≤ 2*horizon) :
    (v.curve t).d (v.knot (shape rounds) t) ≤ ρ (spring/U^12) := by
  rw [curve_eq,Pt.d_comm]
  exact v.round_defect (by xrtrop +cash) b

theorem track (b : |t| ≤ horizon) :
    (v.curve t).d (v.spark t) ≤ ρ (U^910) := by
  have a : |t| ≤ 2*horizon := by trop
  apply (Pt.d_triangle _ (v.knot (shape rounds) t) _).trans
  rtrop [v.close a,v.track_round a]

def inputs (t : ℝˢ) :=
  triple (v.knot (shape rounds) (t+tick)) (v.knot (shape rounds) (t-tick)) (v.curve t)

private theorem neighbor_error (b : |t| ≤ horizon) (i : Pin) :
    (v.neighbors t i).d (v.inputs t i) ≤ ρ (spring/U^12) := by
  cases i <;> simp only [neighbors,inputs,triple]
  · exact v.close (by trop)
  · exact v.close (by trop)
  rw [Pt.d_self]; rtrop

private theorem exact_prox (t) :
    v.curve t = (v.force t).prox weights (v.inputs t) := by
  have h := (room_shape (le_refl rounds)).short
  have g : Size 2 := ⟨le_rfl,spanMax_lb⟩
  have k : (1:ℕˢ) ≤ 2 := by xrtrop +cash
  have s := (v.law h g (t+tick) k).step 1 le_rfl (by xrtrop +cash)
  obtain ⟨l,r⟩ := v.segment_ends h g (t+tick) k
  rw [tsub_self,show (1:ℕˢ)+1 = 2 by xrtrop +cash,l,r,
    v.segment_posn h g _ k,
    show t+tick-(1:ℕˢ)*tick = t by xrtrop +cash,
    show t+tick-(2:ℕˢ)*tick = t-tick by xrtrop +cash, ← v.curve_eq] at s
  exact s

/-- Approximate Euler inequality with slope error much smaller than spring.
All tick clocks here are actual activation clocks (hot increasing). -/
theorem euler (b : |t| ≤ horizon) (Y) :
    v.kin t (v.curve t) + ρ spring * v.loss t (v.curve t) +
        (v.curve t).d Y ^ 2 / 2 ≤
      v.kin t Y + ρ spring * v.loss t Y +
        ρ (spring/U^12) * (v.curve t).d Y := by
  have g := (v.force t).gap weights (v.inputs t) Y
  rw [← v.exact_prox,v.end_price,v.end_price] at g
  suffices v.kin t (v.curve t) + fid weights (v.inputs t) Y ≤
      fid weights (v.inputs t) (v.curve t) + v.kin t Y +
        ρ (spring/U^12) * (v.curve t).d Y from by cash
  unfold kin fid
  focus_sum; intro i
  cash [(v.curve t).d_quad Y (v.inputs t i) (v.neighbors t i),
    (v.inputs t i).d_comm (v.neighbors t i),v.neighbor_error b i]

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
