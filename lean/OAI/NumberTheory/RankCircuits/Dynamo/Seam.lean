/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Orthogonal
public import OAI.NumberTheory.RankCircuits.Dynamo.Mutual

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


omit [A.BoxCompact] in
theorem charge_pair (r t s u) {v} (k : On v) :
    D.charge (.pair r t s u) v = D.charge (.one r t) v + D.charge (.one s u) v := by
  ext
  simp only [Loss.add_apply,charge,tag,Zoom.final_good.cost D damp_zero k,Template.fuel,
    Fuel.shift_one,Fuel.shift_pair,D.fire_pair,D.fire_one,mul_add]

omit [A.BoxCompact] in
theorem charge_tip (f Y) :
    D.charge f tip Y = ρ spring * D.fire f Y := by
  rw [charge,tag,tip,Zoom.final_tag,D.cost_burn_apply _ (by unfold BurnOK; trop)]

def diagonal (X : V.Pt) (r : Row) (t : ℝˢ) (s : Row) (u : ℝˢ) (v : Site) :=
  D.dot X r s (.mk t v) (.mk u v)

@[legal] theorem legal_diagonal : Legal D.diagonal := by unfold diagonal; legal

variable {t u : ℝˢ}

theorem diagonal_off (X r s) (b : |t| ≤ horizon) (c : |u| ≤ horizon) {v} (k : ¬On v) :
    D.diagonal X r t s u v = X := by
  simp only [diagonal,dot,D.single_label _ _ b, D.single_label _ _ c,D.route_off _ _ k]

theorem diagonal_tip (X r s) (b : |t| ≤ horizon) (c : |u| ≤ horizon) :
    D.diagonal X r t s u tip = D.stage (.one r t) (D.stage (.one s u) X) := by
  simp only [diagonal,dot,D.single_label _ _ b,D.single_label _ _ c,route_tip]

omit [A.BoxCompact] in
private theorem reverseRail {F : Loss V} {a b l x r} (h : Rail F a b l x r) :
    Rail F b a r x l :=
  ⟨(add_comm ..).trans h.sum,h.cut.rev,h.cut'.rev,h.right,h.left⟩

namespace Plate

variable {D} {S X : V.Pt} {r s : Row} (p : D.Plate S X r s)
include p

theorem charge_h (b : |t| ≤ horizon) {v} (k : On v) (u) :
    D.charge (.one r t) v (D.diagonal X r t s u v) =ₐ[fine]
      D.charge (.one r t) v (D.route (.one r t) X v) :=
  p.cost b k _

/-- The diagonal nominal point, chosen in one copy of the rails, does
not overpay in either direction thanks to mutuality. -/
theorem charge_v (c : |u| ≤ horizon) {v} (k : On v) (i : Solo) :
    D.charge (.one s u) v (D.dot X r s i (.mk u v)) ≤ₐ[fine]
      D.charge (.one s u) v (D.dot X s r (.mk u v) i) := by
  have e : D.charge (.one s u) v (D.dot X r s i (.mk u v)) ≤
      D.charge (.one s u) v (D.route (.one s u) X v) := by
    rw [dot,D.single_label _ _ c]
    exact p.physics.single_cost _ _ _ _
  trop [p.symm.cost c k i]

theorem staple (b : |t| ≤ horizon) (c : |u| ≤ horizon) {v} (k : On v) :
    Staple (D.charge (.one r t) v) (D.charge (.one s u) v)
      (wa v) (wb v) (D.diagonal X r t s u v)
      (D.diagonal X r t s u (prev v)) (D.diagonal X r t s u (nextSite v)) := by
  refine ⟨D.dot X r s (.mk t v) (.mk u (prev v)),
    D.dot X r s (.mk t (nextSite v)) (.mk u v),?_,?_⟩
  · refine ⟨_,_,_,p.rail (.mk u v) (.mk u (prev v)) b k,
      Close.refl _,Close.refl _,Close.refl _,Close.refl _,?_⟩
    simp only [diagonal,rung]; trop
  exact ⟨_,_,_,reverseRail (p.symm.rail (.mk t v) (.mk t (nextSite v)) c k),
    p.symm.swap_dot _ _,p.symm.swap_dot _ _,p.symm.swap_dot _ _,p.symm.swap_dot _ _,
    p.charge_v c k _⟩

end Plate
end OAI.NumberTheory.RankCircuits.Harp.Instrument
