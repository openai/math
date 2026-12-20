module
public import OAI.NumberTheory.RankCircuits.Dynamo.Calibrated

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)


theorem probe_d (t X Y) :
    (v.probe t X).d (v.probe t Y) ≤ X.d Y := by
  simpa only [Weights.E_const] using!
    ((δ • v.live t).stable .unary).d (fun _ => X) (fun _ => Y)

private theorem probe_compare (t X Y)
    (b : X.d (v.probe t X) ≼ δ) (d : Y.d X ≺ δ) :
    v.live t (v.probe t Y) =ₐ[2] v.live t (v.probe t X) := by
  have p := v.probe_gap t X (v.probe t Y)
  have q := v.probe_gap t Y (v.probe t X)
  have x : (v.probe t X).d Y ≼ δ := by
    trop [Pt.d_triangle (v.probe t X) X Y,Pt.d_comm X Y,Pt.d_comm (v.probe t X) X]
  have y : (v.probe t Y).d X ≼ δ := by
    trop [Pt.d_triangle (v.probe t Y) (v.probe t X) X,Pt.d_comm (v.probe t X) X,
      v.probe_d t Y X]
  have g : δ * v.live t (v.probe t Y) - δ * v.live t (v.probe t X) ≺ δ := by trop
  xtrop only [g]

namespace Attentive
variable {v} (p : v.Attentive) {t} (b : Midwatch t)
include p b


private theorem limit :
    v.live t (v.probe t (v.curve t)) =ₐ[2] 1 ∧
    (v.curve t).d (v.probe t (v.curve t))^2/δ^2 ≤ₐ[2] 3 := by
  have a := p.calibrated b
  have h := p.slope_curve b a
  have l := p.match_live (v.lit_curve (t:=t) (by trop))
  rw [← Voice.a] at l
  rw [← div_pow, ← travel]
  trop [v.travel_le t (v.curve t),v.slope_eq t (v.curve t)]

theorem touched {Y : V.Pt} (d : Y.d (v.curve t) ≺ δ)
    (m : v.D.rateAt v.row t Y =ₐ[2] 1) :
    v.D.Touched v.perm.retire v.row t Y := by
  obtain ⟨x,z⟩ := p.limit b
  have value : v.live t (v.probe t Y) =ₐ[2] 1 :=
    (v.probe_compare t _ _ (by trop) d).trans x
  have drift := Y.abs_d_sub_pair (v.curve t) (v.probe t Y) (v.probe t (v.curve t))
  have r : Y.d (v.probe t Y)^2/δ^2 ≤ₐ[2] 3 := by
    xtrop only [z,d,drift,v.probe_d t Y (v.curve t)]
  obtain ⟨_,_,_,_,h⟩ := p
  have q := (h.drains v.perm.retire v.row t Y).rate v.row t
  unfold live probe at value
  unfold probe δ at r
  refine ⟨m,?_,?_⟩
  · rtrop only [value,v.D.loud_pitch v.perm.retire v.row t _ (q.trans (by trop))]
  · xrtrop only [r]

end Attentive
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
