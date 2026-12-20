module
public import OAI.NumberTheory.RankCircuits.Dynamo.ToggleProfile

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open Zoom Sync

omit [A.BoxCompact] in
private theorem toe (X Y Z : V.Pt) (M : 𝕜)
    (x : X.d Z ^ 2 =ₐ[uR] M)
    (y : Y.d Z ^ 2 =ₐ[uR] Y.d X ^ 2 + M)
    {t} (a : 0 ≤ t) (b : t ≤ 1) :
    Z.d (X.seg Y t) ^ 2 ≤ₐ[uR] M + t^2 * X.d Y ^ 2 := by
  rw [Pt.d_comm]
  rw [Y.d_comm X] at y
  have cn := X.d_seg_sq Y Z a b
  have x' := x.mul_left (z:=1-t) (by trop)
  have y' := y.mul_left (z:=t) (by trop)
  have eq : (1-t)*M + t*(X.d Y ^ 2+M) - t*(1-t)*X.d Y ^ 2 = M + t^2 * X.d Y ^ 2 := by ring
  trop


omit [A.BoxCompact] in
private theorem tilted (X Y Z N : V.Pt) (M H B : 𝕜)
    (xz : X.d Z ^ 2 =ₐ[uR] M) (yz : Y.d Z ^ 2 =ₐ[uR] Y.d X ^ 2 + M)
    (yn : Y.d N ^ 2 =ₐ[uR] H) (xn : X.d N ^ 2 =ₐ[uR] X.d Y ^ 2 + H)
    (zn : Z.d N ^ 2 =ₐ[uR] X.d Y ^ 2 + B)
    {t} (a : 0 ≤ t) (b : t ≤ 1) :
    (Z.seg N t).d (X.seg Y t) ^ 2 ≤ₐ[uR] (1-t)*M + t*H - t*(1-t)*B := by
  have c := Z.d_seg_sq N (X.seg Y t) a b
  have z := toe X Y Z M xz yz a b
  have n := toe Y X N H yn xn (t:=1-t) (by trop) (by trop)
  rw [← X.seg_comm,Y.d_comm X] at n
  have z' := z.mul_left_nonneg (z:=1-t) (by trop) (by trop)
  have n' := n.mul_left_nonneg (z:=t) (by trop) (by trop)
  have zn' := zn.mul_left (z:=t*(1-t)) (by trop)
  have eq : (1-t)*(M+t^2*X.d Y ^ 2) + t*(H+(1-t)^2*X.d Y ^ 2) -
      t*(1-t)*(X.d Y ^ 2 + B) = (1-t)*M + t*H - t*(1-t)*B := by ring
  trop only [c,z',n',zn',eq]


variable {D} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}

namespace Unison

variable (h : D.Unison S P f) {p : Permit} (ok : RetireOK p.retire)
include h ok

theorem roll_cross {X Y} (x : D.Trail p S X) (y : D.Trail p S Y)
    {s t} (a : |s| ≤ 1) (b : |t| ≤ 1) :
    (P (toggle p.retire s) X).d (P (toggle p.retire t) Y)^2
      =ₐ[uR] X.d Y ^ 2 + roll f (t-s) := by
  have g := h.cross ok x y (toggle_passage ok a b)
  rw [twofold_sum ok] at g
  unfold roll uR
  xrtrop [f.le_sq (t-s),f.nonneg (t-s)]

theorem roll_path {X} (x : D.Trail p S X) {s t} (a : |s| ≤ 1) (b : |t| ≤ 1) :
    (P (toggle p.retire s) X).d (P (toggle p.retire t) X)^2 =ₐ[uR] roll f (t-s) := by
  simpa using h.roll_cross ok x x a b

theorem roll_from {X Y} (x : D.Trail p S X) (y : D.Trail p S Y)
    {t} (b : |t| ≤ 1) :
    X.d (P (toggle p.retire t) Y)^2 =ₐ[uR] X.d Y ^ 2 + roll f t := by
  simpa using h.roll_cross ok x y (s:=0) (by trop) b


theorem fuse {X Y} (x : D.Trail p S X) (y : D.Trail p S Y)
    {s} (b : |s| ≤ tick) :
    ((P (toggle p.retire (thinFraction*s)) X).seg
      (P (toggle p.retire (-((1-thinFraction)*s))) Y) zR).d
        (X.seg Y zR) ≤ zR*(τ/uR^16) := by
  have a : |thinFraction*s| ≤ 1 := by trop
  have c : |-((1-thinFraction)*s)| ≤ 1 := by trop
  have e := tilted X Y _ _ _ _ _
    (by simpa using h.roll_from ok x x a)
    (h.roll_from ok y x a)
    (by simpa using h.roll_from ok y y c)
    (h.roll_from ok x y c)
    (h.roll_cross ok x y a c)
    (t:=zR) (by trop) (by trop)
  rw [show -((1-thinFraction)*s)-thinFraction*s = -s from by ring, roll_neg,roll_neg] at e
  have g := roll_fuse f (fun t => P (toggle p.retire t) X)
    (fun u a w c => h.roll_path ok x a c) b
  trop

end Unison
end OAI.NumberTheory.RankCircuits.Harp.Instrument
