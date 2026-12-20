/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Route
public import OAI.NumberTheory.RankCircuits.Dynamo.Circulation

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


/-- A move transports final sequential executions for an unused slot. -/
structure Echo (r : Row) (X : V.Pt) (M : V.Pt → V.Pt) : Prop where
  close (i : Duo) :
    Close fine (D.duoseg r i (M X)) (M (D.duoseg r i X))
  isom (i j : Duo) :
    (D.duoseg r i (M X)).d (D.duoseg r j (M X)) =ₐ[fine]
      (D.duoseg r i X).d (D.duoseg r j X)
  cost {t} (b : |t| ≤ horizon) {v} (k : On v) :
    D.charge (.one r t) v (D.route (.one r t) (M X) v) =ₐ[fine]
      D.charge (.one r t) v (D.route (.one r t) X v)

/-- A pair of unused slots with echo properties. -/
structure Plate (S X : V.Pt) (r s : Row) : Prop where
  physics : D.Physics S
  passive : ∃ p : Permit, D.Trail p S X ∧ r ∉ p.rows ∧ s ∉ p.rows
  ne : r ≠ s
  h (j : Duo) : D.Echo r X (D.duoseg s j)
  v (i : Duo) : D.Echo s X (D.duoseg r i)

/-- Grid point: r label after s label. -/
def cell (X : V.Pt) (r s : Row) (i j : Duo) :=
  D.duoseg r i (D.duoseg s j X)

def dot (X : V.Pt) (r s : Row) (i j : Solo) :=
  D.single r i (D.single s j X)

theorem duo_cell (X : V.Pt) (r s : Row) (i j : Solo) :
    D.cell X r s i.duo j.duo = D.dot X r s i j := by simp [cell,dot]

namespace Plate

variable {D} {S X : V.Pt} {r s : Row} (p : D.Plate S X r s)
include p

theorem symm : D.Plate S X s r := by
  obtain ⟨_,a,b,c⟩ := p.passive
  exact ⟨p.physics,⟨_,a,c,b⟩,p.ne.symm,p.v,p.h⟩

theorem swap (i j) : Close fine (D.cell X r s i j) (D.cell X s r j i) :=
  (p.h j).close i

theorem swap_dot (i j) : Close fine (D.dot X r s i j) (D.dot X s r j i) := by
  rw [← duo_cell,← duo_cell]
  exact p.swap _ _

theorem session {t} (b : |t| ≤ horizon) :
    D.Session S Zoom.final 0 (.one r t) X := by
  obtain ⟨_,a,f,_⟩ := p.passive
  exact ⟨⟨p.physics,⟨_,a,by simpa⟩,((centered_one ..).mpr b).warm⟩,
    Zoom.final_good,damp_zero⟩

theorem pairSession {t u} (b : |t| ≤ horizon) (c : |u| ≤ horizon) :
    D.Session S Zoom.final 0 (.pair r t s u) X := by
  obtain ⟨_,a,f,g⟩ := p.passive
  exact ⟨⟨p.physics,⟨_,a,by simp [f,g]⟩,((centered_pair ..).mpr ⟨p.ne,b,c⟩).warm⟩,
    Zoom.final_good,damp_zero⟩

theorem single_bound (i : Solo) : (D.single r i X).d X ≼ₐ[size] 1 := by
  have h := (p.session i.time_le).root_d i.site
  unfold single
  xrtrop unfold [rQ]

theorem seg_bound (i : Duo) : (D.duoseg r i X).d X ≼ₐ[size] 1 := by
  have a : 0 ≤ ρ i.ratio := by rtrop
  have b : ρ i.ratio ≤ 1 := by rtrop
  unfold duoseg
  trop [Pt.d_seg (D.single r i.a X) (D.single r i.b X) X a b,
    p.single_bound i.a,p.single_bound i.b]

theorem cell_bound (i j) : (D.cell X r s i j).d X ≼ₐ[size] 1 := by
  have t := Pt.d_triangle (D.cell X r s i j) (D.duoseg r i X) X
  unfold cell at t ⊢
  trop [p.seg_bound i,p.symm.seg_bound j,D.duoseg_d r (D.duoseg s j X) X i]

theorem distance_bound (i j k l) :
    (D.cell X r s i j).d (D.cell X r s k l) ≼ₐ[size] 1 := by
  trop [p.cell_bound i j,p.cell_bound k l,X.d_comm (D.cell X r s k l),
    Pt.d_triangle (D.cell X r s i j) X (D.cell X r s k l)]

theorem hDist (i k j) :
    (D.cell X r s i j).d (D.cell X r s k j) =ₐ[fine]
      (D.duoseg r i X).d (D.duoseg r k X) :=
  (p.h j).isom i k

theorem vDist (i j l) :
    (D.cell X r s i j).d (D.cell X r s i l) =ₐ[fine]
      (D.duoseg s j X).d (D.duoseg s l X) := by
  trop [(p.swap i j).d (p.swap i l),p.symm.hDist j l i]

theorem cost {t} (b : |t| ≤ horizon) {v} (k : On v) (j : Solo) :
    D.charge (.one r t) v (D.dot X r s (.mk t v) j) =ₐ[fine]
      D.charge (.one r t) v (D.route (.one r t) X v) := by
  have e := (p.h j.duo).cost b k
  rw [D.duoseg_duo] at e
  rw [dot,D.single_label _ _ b]
  exact e

end Plate
end OAI.NumberTheory.RankCircuits.Harp.Instrument
