module
public import OAI.NumberTheory.RankCircuits.Dynamo.Stagger

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

/-- Witness that the a-side diagonal edge (from X to L) can be billed to
F, at the expense of a flux to the b-side. Rail with center x₁ at X; mate
center x₂ at U (other slot only shifted); other first-rail neighbor r₁ at W.
Close replacements have the indicated scale. -/
def Half (F : Loss V) (a b : 𝕜) (X L U W : V.Pt) :=
  ∃ l x r, Rail F a b l x r ∧
    Close fine x.1 X ∧ Close fine l.2 L ∧
    Close fine x.2 U ∧ Close fine r.1 W ∧
    F X ≤ₐ[fine] F x.1

theorem Rail.lower {F : Loss V} {a b} {l x r} (h : Rail F a b l x r)
    {Y} (d : Close report x.1 Y) :
    F x.1 ≤ₐ[report] F Y := by
  have e := h.cut.test Y
  have u := mul_le_mul_of_nonneg_left (work_le x.1 Y l.1) h.cut.nonnegA
  have v := mul_le_mul_of_nonneg_left (work_le x.1 Y r.1) h.cut.nonnegB
  trop [d.symm,h.coeff,h.left.base_bound,h.right.base_bound]

private theorem approx_sq {Y Z D : V.Pt}
    (m : D.d Y ≼ₐ[report] 1)
    (d : long * Z.d Y ≺ₐ[report] 1) :
    long * D.d Y ^ 2 =ₐ[report] long * D.d Z ^ 2 := by
  rw [Pt.d_comm D Y,Pt.d_comm D Z]
  rw [Pt.d_comm] at m
  xtrop [Z.abs_d_sub Y D,long*((Z.d D-Y.d D)*(Z.d D+Y.d D))]

private theorem work_congr {X Y Z D E : V.Pt}
    (c : Close report X Y) (d : Close report D E)
    (m : X.d D ≼ₐ[report] 1) (b : Z.d X ≼ₐ[report] 1) :
    work X Z D =ₐ[report] work Y Z E := by
  unfold work
  trop [c.sq d m,(Close.refl Z).sq c b,
    (Close.refl Z).sq d (by trop [Z.d_triangle X D])]

/-- Scaled stagger flux. -/
def phi (X Z U : V.Pt) (a : 𝕜) :=
  long * Z.d (step X U a) ^ 2 / 2

namespace Half

variable {F : Loss V} {a b} {X L U W : V.Pt}
  (h : Half F a b X L U W)
include h

theorem lower {Y} (c : Close report X Y) : F X ≤ₐ[report] F Y := by
  obtain ⟨_,x,_,g,cx,_,_,_,p⟩ := h
  have d : Close report x.1 X := by trop
  trop [g.lower (d.trans c)]

theorem bill [A.BoxCompact] {Z} (m : Z.d X ≼ₐ[report] 1) :
    F X ≤ₐ[report] F Z + a*work X Z L + (phi X Z W b - phi X Z U a) := by
  obtain ⟨l,x,r,g,cx,cl,cu,cw,p⟩ := h
  obtain ⟨Y,k,d,sy⟩ := g.mixed
  have cf := g.coeff
  have c : Close report X Y :=
    (show Close report X x.1 by trop [cx.symm]).trans d
  have wm : work X Z L =ₐ[report] work Y Z l.2 :=
    work_congr c (by trop [cl.symm])
      (by trop [cx.d cl,g.left.symm.bound,l.2.d_comm x.1]) m
  have dy : Z.d Y ≼ₐ[report] 1 := by trop [(Close.refl Z).d c]
  have su : Close fine (step x.1 x.2 a) (step X U a) :=
    cx.seg cu (by xtrop) (by xtrop)
  have sv : Close fine (step x.1 r.1 b) (step X W b) :=
    cx.seg cw (by xtrop) (by xtrop)
  have dr : Z.d (step x.1 r.1 b) ≼ₐ[report] 1 := by
    have t := x.1.d_seg_start r.1 (show 0 ≤ b/long by xtrop) (by xtrop)
    rw [← step,Pt.d_comm] at t
    trop only [t,g.right.base_bound,m,cf,cx,(Close.refl Z).d cx,
      Z.d_triangle x.1 (step x.1 r.1 b)]
  have bill : long * work Y Z (step x.1 r.1 b) ≤ₐ[report]
      phi X Z W b - phi X Z U a := by
    have eu := approx_sq dy (Z:=step X U a) (by trop only [sy,su.side Y])
    have ev := approx_sq dr (Z:=step X W b) (by trop only [sv.symm])
    unfold work phi
    xtrop only [eu,ev,long * Y.d (step x.1 r.1 b) ^ 2]
  xtrop only [bill,g.lower d,p,k.test Z,wm,cf,a*(work X Z L - work Y Z l.2)]

end Half
end OAI.NumberTheory.RankCircuits.Dynamo.RP
