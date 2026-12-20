module
public import OAI.NumberTheory.RankCircuits.Dynamo.Seam

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


theorem route_swap (r t s u X v) :
    D.route (.pair r t s u) X v = D.route (.pair s u r t) X v := by
  refine congrFun (D.run_eq _ X Zoom.final_good damp_zero
    (D.route (.pair s u r t) X) (by legal)
    (fun _ k => D.route_off _ _ k) ?_) v
  intro i k
  have h : D.charge (.pair r t s u) i = D.charge (.pair s u r t) i := by
    rw [D.charge_pair _ _ _ _ k,D.charge_pair _ _ _ _ k,add_comm]
  unfold charge tag at h
  rw [h]
  exact D.run_on _ _ Zoom.final_good damp_zero k

theorem stage_swap (r t s u X) :
    D.stage (.pair r t s u) X = D.stage (.pair s u r t) X :=
  D.route_swap _ _ _ _ _ tip

namespace Plate

variable {D} {S X : V.Pt} {r s : Row} (p : D.Plate S X r s)
include p
variable {t u : ℝˢ} (b : |t| ≤ horizon) (c : |u| ≤ horizon)
include b c

private theorem radius (v) : (D.route (.pair r t s u) X v).d X ≼ₐ[size] 1 := by
  have h := (p.pairSession b c).root_d v
  unfold route
  xrtrop unfold [rQ]

private theorem length (v w) :
    (D.route (.pair r t s u) X v).d (D.route (.pair r t s u) X w) ≼ₐ[size] 1 := by
  trop [p.radius b c v,p.radius b c w,X.d_comm (D.route (.pair r t s u) X w),
    (D.route (.pair r t s u) X v).d_triangle X (D.route (.pair r t s u) X w)]

theorem route_diag (v) :
    Close report (D.route (.pair r t s u) X v) (D.diagonal X r t s u v) := by
  suffices (D.route (.pair r t s u) X v).d (D.diagonal X r t s u v) ^ 2 ≤ₐ[report] 0 from by trop
  refine barrier (by xrtrop unfold [rQ])
    (fun v => (D.route (.pair r t s u) X v).d (D.diagonal X r t s u v) ^ 2)
    (by legal) ?_ ?_ v
  · intro i k
    rw [D.diagonal_off _ _ _ b c k,D.route_off _ _ k,Pt.d_self]
    trop
  intro i k
  have d : X.d (D.diagonal X r t s u i) ≼ₐ[size] 1 := by
    rw [Pt.d_comm,diagonal,← duo_cell]
    exact p.cell_bound _ _
  refine (p.staple b c k).drift ?_ ?_
  · trop [p.radius b c i,(D.route (.pair r t s u) X i).d_triangle X (D.diagonal X r t s u i)]
  rw [← D.charge_pair _ _ _ _ k]
  exact D.cut _ _ k

theorem price_h {v} (k : On v) :
    D.charge (.one r t) v (D.route (.pair r t s u) X v) =ₐ[report]
      D.charge (.one r t) v (D.route (.one r t) X v) := by
  have cut := D.cut (.pair r t s u) X k
  rw [D.charge_pair _ _ _ _ k] at cut
  have a := ((p.staple b c k).prices cut (p.route_diag b c v).symm
    (by trop [p.length b c v (prev v)])
    (by trop [p.length b c v (nextSite v)])).1
  trop [p.charge_h b k u]

theorem route_metric {t' u'} (b' : |t'| ≤ horizon) (c' : |u'| ≤ horizon)
    (v w) :
    (D.route (.pair r t s u) X v).d (D.route (.pair r t' s u') X w) ^ 2 =ₐ[report]
      (D.route (.one r t) X v).d (D.route (.one r t') X w) ^ 2 +
      (D.route (.one s u) X v).d (D.route (.one s u') X w) ^ 2 := by
  have d : (D.diagonal X r t s u v).d (D.diagonal X r t' s u' w) ≼ₐ[size] 1 :=
    p.dot_bound _ _ _ _
  have e := (p.route_diag b c v).symm.sq (p.route_diag b' c' w).symm (by trop)
  unfold diagonal at e
  have o := p.orthogonal (.mk t v) (.mk u v) (.mk t' w) (.mk u' w)
  rw [D.single_label _ _ b,D.single_label _ _ c,
    D.single_label _ _ b',D.single_label _ _ c'] at o
  trop

theorem stage_pair :
    Close report (D.stage (.pair r t s u) X) (D.stage (.one r t) (D.stage (.one s u) X)) := by
  rw [← D.diagonal_tip _ _ _ b c]
  exact p.route_diag b c tip

theorem stage_price :
    D.fire (.one r t) (D.stage (.pair r t s u) X) =ₐ[report]
      D.fire (.one r t) (D.stage (.one r t) X) := by
  have a := p.price_h b c on_tip
  rw [charge_tip,charge_tip,route_tip,route_tip] at a
  have d : (1:𝕜) ≼ₐ[report] ρ spring := by xrtrop unfold [rQ]
  xtrop

theorem stage_metric {t' u'} (b' : |t'| ≤ horizon) (c' : |u'| ≤ horizon) :
    (D.stage (.pair r t s u) X).d (D.stage (.pair r t' s u') X) ^ 2 =ₐ[report]
      (D.stage (.one r t) X).d (D.stage (.one r t') X) ^ 2 +
      (D.stage (.one s u) X).d (D.stage (.one s u') X) ^ 2 :=
  p.route_metric b c b' c' tip tip

end Plate
end OAI.NumberTheory.RankCircuits.Harp.Instrument
