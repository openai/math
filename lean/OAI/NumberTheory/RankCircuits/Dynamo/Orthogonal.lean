/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Sheet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

private theorem reverse {x y : Rod V} (h : Aligned x y) :
    2*work x.2 x.1 y.2 =ₐ[sharp] -cross x y := by
  unfold work cross
  trop [h.diag,h.base_sq]

private theorem forward (x y : Rod V) :
    work x.1 x.2 y.1 = cross x y/2 := by
  rw [work,cross,x.2.d_comm x.1]

theorem Rail.harmonic {F : Loss V} {a b l x r} (h : Rail F a b l x r) (k : Rod V)
    (e : F x.1 =ₐ[sharp] F x.2)
    (c : cross x l =ₐ[sharp] cross x k - cross l k)
    (d : cross x r =ₐ[sharp] cross x k - cross r k) :
    cross x k =ₐ[sharp] a*cross l k + b*cross r k := by
  have cf := h.coeff
  have u := h.cut.test x.2
  rw [forward,forward] at u
  have v := h.cut'.test x.1
  have z : a * cross x l + b * cross x r =ₐ[sharp] 0 := by
    xtrop only [u,v,e,cf,reverse h.left,reverse h.right,
      a*(2*work x.2 x.1 l.2 + cross x l),
      b*(2*work x.2 x.1 r.2 + cross x r)]
  xtrop only [z,c,d,cf,h.sum,a*(cross x l-(cross x k-cross l k)),
    b*(cross x r-(cross x k-cross r k)),(a+b)*cross x k]

end OAI.NumberTheory.RankCircuits.Dynamo.RP
namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


theorem single_site (X : V.Pt) (r : Row) (i : Solo) :
    D.single r (.mk i.time i.site) X = D.single r i X :=
  D.single_label X r i.time_le i.site

namespace Plate
variable {D} {S X : V.Pt} {r s : Row} (p : D.Plate S X r s)
include p

private theorem cross_rear (j k i) :
    cross (D.rung X r s j k i) (D.rung X r s j k rear) =ₐ[sharp] 0 := by
  rw [show D.rung X r s j k i = D.rung X r s j k (.mk i.time i.site) by
    simp [rung,dot,single_site]]
  apply RP.harmonic (by xrtrop unfold [rQ])
    (fun v => cross (D.rung X r s j k (.mk i.time v)) (D.rung X r s j k rear))
    (by legal) _ _ i.site
  · intro v m
    simp only [rung,dot,D.single_label _ _ i.time_le,D.route_off _ _ m,
      single_rear,cross_self]
  intro v m
  apply (p.rail j k i.time_le m).harmonic _
  · simp only [rung]
    trop [p.cost i.time_le m j,p.cost i.time_le m k]
  · exact p.curl_free _ _ _ _ _
  exact p.curl_free _ _ _ _ _

theorem cross_zero (j k i l) :
    cross (D.rung X r s j k i) (D.rung X r s j k l) =ₐ[sharp] 0 := by
  trop [p.curl_free j k i l rear,p.cross_rear j k i,p.cross_rear j k l]

theorem dot_bound (i j k l) :
    (D.dot X r s i j).d (D.dot X r s k l) ≼ₐ[size] 1 := by
  rw [← duo_cell,← duo_cell]
  exact p.distance_bound _ _ _ _

/-- Cartesian metric addition. -/
theorem orthogonal (i j k l) :
    (D.dot X r s i j).d (D.dot X r s k l) ^ 2 =ₐ[sharp]
      (D.single r i X).d (D.single r k X) ^ 2 +
      (D.single s j X).d (D.single s l X) ^ 2 := by
  have z := p.cross_zero l j i k
  simp only [rung,cross] at z
  have a := p.hDist i.duo k.duo l.duo
  have b := p.vDist i.duo l.duo j.duo
  simp only [duo_cell,duoseg_duo] at a b
  rw [Pt.d_comm (D.single s j X)]
  xtrop [p.dot_bound i l k l,p.dot_bound i l i j]

end Plate
end OAI.NumberTheory.RankCircuits.Harp.Instrument
