/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.WithPrice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


/-- Traits used by the sharp tester. -/
structure Resists (t : ℝˢ) (c : 𝕜) (X : V.Pt) : Prop where
  watch : Midwatch t
  cost : τ^3 ≤ c ∧ c ≤ τ
  fired : ∃ d, v.D.Fired v.perm v.S (.burn (v.f t) d) X
  price : v.loss t X ≼ 1 + v.a t
  resists (Y) :
    v.kin t X + c * v.loss t X ≤
    v.kin t Y + c * v.loss t Y + τ/uR^11 * X.d Y

def melt (t : ℝˢ) (c : 𝕜) :=
  (c • v.loss t).prox weights (v.neighbors t)

def kmin (t : ℝˢ) :=
  leanR * (1-leanR) * v.arcD (t+tick) (t-tick)^2 / 2

def between (t : ℝˢ) :=
  (v.curve (t+tick)).seg (v.curve (t-tick)) leanR

variable {t : ℝˢ} {c : 𝕜}

theorem resists_curve (b : Midwatch t) : v.Resists t τ (v.curve t) where
  watch := b
  cost := by trop
  fired := ⟨_, v.fired (by trop)⟩
  price := show v.a t ≼ _ from by trop
  resists Y := by
    change _ + _ * v.a t ≤ _
    trop only [v.euler' b Y]


theorem melt_upper (t) (p : 0 ≤ c) (Y) :
    v.kin t (v.melt t c) + c * v.loss t (v.melt t c) ≤ v.kin t Y + c * v.loss t Y := by
  rw [add_comm, add_comm (v.kin t Y)]
  simpa only [Loss.smul_apply,max_eq_left p] using!
    (c • v.loss t).prox_le weights (v.neighbors t) Y

theorem kmin_le (t X) : v.kmin t ≤ v.kin t X := by
  unfold kmin arcD
  have g := (v.curve (t+tick)).d_seg_sq (v.curve (t-tick)) X (t:=leanR) (by trop) (by trop)
  rw [kin_pair,Pt.d_comm X,Pt.d_comm X]
  cash

theorem kmin_eq (t) : v.kin t (v.between t) = v.kmin t := by
  rw [kin_pair,between,Pt.d_seg_start _ _ (by trop) (by trop),
    Pt.d_seg_end _ _ (by trop) (by trop)]
  unfold kmin arcD
  ring

namespace Regular

variable {v} (p : v.Regular) (b : Midwatch t)
include p b

theorem cost_between : v.loss t (v.between t) ≼ 1 + v.a t := by
  have g := (v.loss t).convex (v.curve (t+tick)) (v.curve (t-tick))
    (t:=leanR) (by trop) (by trop)
  rw [← between] at g
  have plus := v.loss_curve (t:=t) (s:=t+tick) (by trop) (by trop) (by trop)
  have minus := v.loss_curve (t:=t) (s:=t-tick) (by trop) (by trop) (by trop)

  have h (s) (u : |s| ≤ 1) : cold s ≼ 1 := by xrtrop [cold_taylor u]
  trop [p.prices b,h (t-(t+tick)) (by trop),h (t-(t-tick)) (by trop)]

theorem resists_melt (w : τ^3 ≤ c ∧ c ≤ τ) : v.Resists t c (v.melt t c) where
  watch := b
  cost := w
  fired := by
    have d : BurnOK c.val := by unfold BurnOK; xrtrop unfold [τ]
    refine ⟨c.val, weights, v.neighbors t, ?_, ?_, ?_⟩
    · simp [perm,f,d]; trop
    · intro i
      cases i <;> exact (v.fired (by trop)).output
    rw [v.D.cost_burn _ d]
    simp; rfl
  price := by
    have u := v.melt_upper t (c:=c) (by trop) (v.between t)
    rw [kmin_eq] at u
    xtrop [v.kmin_le t (v.melt t c),p.cost_between b]
  resists Y := (v.melt_upper t (by trop) Y).trans (by trop)

end Regular
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
