module
public import OAI.NumberTheory.RankCircuits.Dynamo.Knot
public import OAI.NumberTheory.RankCircuits.Dynamo.Interpol
public import OAI.NumberTheory.RankCircuits.Dynamo.Perturb

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- Ample room above e to place an arc gate. -/
def Short (e : Template) : Prop := ∃ n, Ready n e ∧ n+1 ≤ depthMax

theorem Short.good {e} (h : Short e) : e.Good := by
  obtain ⟨_,a,b⟩ := h
  exact a.good (by xrtrop +cash)

theorem Short.arc {e} (h : Short e) {K} (s : Size K) {i} (b : i ≤ K) :
    (Zoom.arc K i e).Good :=
  let ⟨_,a,c⟩ := h
  (a.arc s b).good c

theorem Short.pred {e} (h : Short e) {K} (s : Size K) (i) :
    (Zoom.pred K i e).Good :=
  let ⟨_,a,c⟩ := h
  (a.pred s i).good c

structure Voice (E : EC.Env) {A : Arena topS} [A.BoxCompact] (V : A.Obj) where
  D : Instrument E V
  S : V.Pt
  p : Permit
  X : V.Pt
  row : Row
  physics : D.Physics S
  trail : D.Trail p S X
  fresh : row ∉ p.rows

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def knot (e : Template) (t : ℝˢ) := v.D.out e (.one v.row t) v.X
def guess (e : Template) (K i : ℕˢ) := v.knot (pred K i e)
def defect (e : Template) (K i : ℕˢ) (t) := (v.knot e t).d (v.guess e K i t)

@[legal] theorem legal_knot : Legal v.knot := by unfold knot; legal
@[legal] theorem legal_guess : Legal v.guess := by unfold guess; legal
@[legal] theorem legal_defect : Legal v.defect := by unfold defect; legal

@[trop_trigger defect, cash_rule rhs]
theorem defect_nonneg (e K i t) : 0 ≤ v.defect e K i t := Pt.d_nonneg ..

@[simp] theorem guess_left (e K t) : v.guess e K 0 t = v.knot e t := by simp [guess,pred]
@[simp] theorem guess_right (e K t) : v.guess e K K t = v.knot e t := by simp [guess,pred]

variable {e : Template} {t : ℝˢ}

theorem session (h : e.Good) (b : |t| ≤ clockCap/2) :
    v.D.Session v.S e 0 (.one v.row t) v.X :=
  ⟨⟨v.physics,⟨_,v.trail,by simp [v.fresh]⟩,(band_one _ _ _ (by trop)).mpr b⟩,h,damp_zero⟩

theorem distance (h : e.Good) {f} (k : Template.Good f) (b : |t| ≤ clockCap/2) :
    (v.knot e t).d (v.knot f t) ≤ 2 * ρ (W^4) :=
  (v.session h b).diameter (v.session k b) rfl h.terminal_on k.terminal_on

theorem defect_le (h : Short e) {K} (s : Size K) (b : |t| ≤ clockCap/2) (i) :
    v.defect e K i t ≤ 2 * ρ (W^4) :=
  v.distance h.good (h.pred s i) b

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
