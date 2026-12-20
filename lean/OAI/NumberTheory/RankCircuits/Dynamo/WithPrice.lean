/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.SteadyVoice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


variable {t : ℝˢ}

theorem euler' (b : Midwatch t) (Y) :
    v.kin t (v.curve t) + τ * v.a t + (v.curve t).d Y ^ 2/2 ≤
      v.kin t Y + τ * v.loss t Y + (τ/uR^11) * (v.curve t).d Y := by
  apply (v.euler (by trop) Y).trans
  unfold τ
  gcongr
  · exact Pt.d_nonneg ..
  xrtrop unfold [uR]

theorem kin_pair (t Y) :
    v.kin t Y = ((1-leanR)*Y.d (v.curve (t+tick)) ^ 2 +
      leanR*Y.d (v.curve (t-tick)) ^ 2)/2 := by
  simp only [kin,fid,weights_E,neighbors,triple]

theorem kin_center (t) :
    v.kin t (v.curve t) = ((1-leanR)*v.arcD t (t+tick)^2 +
      leanR*v.arcD t (t-tick)^2)/2 := v.kin_pair ..

theorem arcD_double (t) : v.arcD (t+tick) (t-tick)^2 ≤
    2*(v.arcD t (t+tick)^2 + v.arcD t (t-tick)^2) := by
  unfold arcD
  cash [(v.curve (t+tick)).d_triangle (v.curve t) (v.curve (t-tick)),
    (v.curve (t+tick)).d_comm (v.curve t), (v.curve t).d (v.curve (t+tick)) - (v.curve t).d (v.curve (t-tick))]


namespace Regular
variable {v} (p : v.Regular) (b : Midwatch t)
include p b

private theorem hot_test :
    drift * (hR^2 * v.pace) ≤ₐ[uR]
      τ * (v.loss t (v.curve (t+tick)) - v.a t) + (τ/uR^11)*v.arcD t (t+tick) := by
  have g := v.euler' b (v.curve (t+tick))
  rw [kin_center,kin_pair,Pt.d_self] at g
  rw [← arcD, ← arcD] at g
  xtrop [p.steps b,v.arcD_double t]

private theorem cold_test :
    -drift * (hR^2 * v.pace) ≤ₐ[uR]
      τ * (v.loss t (v.curve (t-tick)) - v.a t) + (τ/uR^11)*v.arcD t (t-tick) := by
  have g := v.euler' b (v.curve (t-tick))
  rw [kin_center,kin_pair,Pt.d_self,Pt.d_comm (v.curve (t-tick))] at g
  rw [← arcD, ← arcD] at g
  xtrop [p.steps b,v.arcD_double t]

private theorem marginal :
    v.loss t (v.curve (t+tick)) - v.a t - hR*v.a t ≺ hR*(1+v.a t) ∧
    v.loss t (v.curve (t-tick)) - v.a t + hR*v.a t ≺ hR*(1+v.a t) := by
  have plus := v.loss_curve (t:=t) (s:=t+tick) (by trop) (by trop) (by trop)
  have minus := v.loss_curve (t:=t) (s:=t-tick) (by trop) (by trop) (by trop)
  rw [show t-(t+tick) = -tick from by ring] at plus
  rw [sub_sub_cancel] at minus
  have h := cold_taylor (s:= -tick) (by trop)
  rw [show ρ (-tick) = -hR from by xrtrop unfold [hR]] at h
  have c : |cold tick - 1 + hR| ≤ hR^2 := cold_taylor (by trop)
  xtrop [p.prices b]

/-- Squared speed ≈ energy. -/
theorem with_price : v.a t - v.pace ≺ 1 + v.pace := by

  have dd : drift * (hR^2*v.pace) - τ*(hR*v.pace) ≺ τ*hR*(1+v.pace) := by
    xtrop [drift_tick]
  have err :
      τ/uR^11*v.arcD t (t+tick) ≺ τ*hR*(1+v.pace) ∧
      τ/uR^11*v.arcD t (t-tick) ≺ τ*hR*(1+v.pace) := by trop [p.steps b]
  have est : drift * (hR^2*v.pace) - τ*(hR*v.a t) ≺ τ*hR*(1+v.pace+v.a t) := by

    have m1 : τ * (v.loss t (v.curve (t+tick)) - v.a t) - τ*(hR*v.a t)
        ≺ τ*hR*(1+v.a t) := by xtrop only [(p.marginal b).1]
    have m2 : τ * (v.loss t (v.curve (t-tick)) - v.a t) + τ*(hR*v.a t)
        ≺ τ*hR*(1+v.a t) := by xtrop only [(p.marginal b).2]
    trop only [err,p.hot_test b,p.cold_test b,m1,m2,
      show -drift * (hR^2*v.pace) = -(drift * (hR^2*v.pace)) from neg_mul ..]
  xtrop only [dd,est]

end Regular
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
