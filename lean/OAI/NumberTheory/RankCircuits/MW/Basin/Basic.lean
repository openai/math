/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public import OAI.NumberTheory.RankCircuits.MW.Rotor.Basic
public import OAI.NumberTheory.RankCircuits.MW.Stage.Convex
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.Assembly.Capped

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Cabinet Assembly
open EmbedStd (up)
open scoped Square.CastFees Stage.Bounds Rotor.Hints

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {C : Cabinet} {S : Stage C.z} {R : Rotor C S}

variable (S) in
theorem Stage.sd (X Y : S.V.Flag) : sqDist X Y = (X.nd Y)^2 := by
  rw [Flag.nd_sq,Flag.d_sq_pair,S.volume,sqDist]; unfold dot; ring

/-- Macroscopic scale choices. The word "Basin" suggests the piece
of a macro limit at bounded distance from a center. -/
structure Basin (R : Rotor C S) where
  c : ℝˢ
  origin : S.V.Flag
  /-- Common price unit. -/
  rate : ℝ
  pos : 0 < rate
  cap : R.Cap c

namespace Basin
variable (B : Basin R)

theorem nn : 0 ≤ B.c := B.cap.1
theorem bounded : R.b.Mod B.c := B.cap.2
theorem mod : S.r.Mod B.c := by trop only [B.bounded,R.below]
theorem mod_u : C.u.Mod B.c := by trop only [B.mod]

structure Pt where
  flag : S.V.Flag
  box : flag.box B.c
  close : flag.nd B.origin ≼ 1

namespace Pt
variable {B} (X Y Z : B.Pt)
open Arena.Pt

theorem mem {Y : S.V.Flag} (near : Y.nd X.flag ≼ 1) : Y.nd B.origin ≼ 1 := by
  trop -triggers only [X.close,near,d_triangle Y.unitPt X.flag.unitPt B.origin.unitPt,
    d_nonneg Y.unitPt B.origin.unitPt]

theorem pair : X.flag.nd Y.flag ≼ 1 := by
  trop -triggers only [X.close,Y.close,d_nonneg X.flag.unitPt Y.flag.unitPt,
    d_comm B.origin.unitPt Y.flag.unitPt,d_triangle X.flag.unitPt B.origin.unitPt Y.flag.unitPt]

instance : PseudoMetricSpace B.Pt where
  dist x y := sts (x.flag.nd y.flag)
  dist_self x := (has_sts (x.pair x)).unique (by simpa [Flag.nd] using (HasSt.zero (K:=C.G.R)))
  dist_comm x y := congrArg _ (d_comm ..)
  dist_triangle x y z :=
    ((has_sts (x.pair z)).le ((has_sts (x.pair y)).add (has_sts (y.pair z)))).mpr
      (.of_le (d_triangle ..))

theorem nd : HasSt (X.flag.nd Y.flag) (dist X Y) := has_sts (X.pair Y)
theorem sd : HasSt (sqDist X.flag Y.flag) (dist X Y ^ 2) := by rw [S.sd]; exact (X.nd Y).pow _


end Pt

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
  {t : ℝ}

theorem up_nn (p : 0 ≤ t) : 0 ≤ (up t : K) := by rw [← EmbedStd.zero]; exact (EmbedStd.le ..).mpr p
theorem up_pos (p : 0 < t) : 0 < (up t : K) := by rw [← EmbedStd.zero]; exact (EmbedStd.lt ..).mpr p
theorem up_le (p : t ≤ 1) : (up t : K) ≤ 1 := by rw [← EmbedStd.one]; exact (EmbedStd.le ..).mpr p
end

variable {B} (X Y Z W : B.Pt)
open Arena.Pt hiding seg

theorem image (t) : (X.flag.seg Y.flag (std t)).unitPt =
    X.flag.unitPt.seg Y.flag.unitPt (up t) := by
  simpa only [Scale.res_std] using! Flag.unitPt_seg X.flag Y.flag (show C.G.Mod (std t) from by trop)

def seg (t : ℝ) : B.Pt :=
  if p : 0 ≤ t ∧ t ≤ 1 then ⟨X.flag.seg Y.flag (std t), Flag.Within.seg X.box Y.box _, by
    rw [Flag.nd,image]
    trop -triggers only [X.close,Y.close, d_seg_sq X.flag.unitPt Y.flag.unitPt B.origin.unitPt
      (up_nn p.1) (up_le p.2), EmbedStd.bounded (K:=C.G.R) t,
      X.pair Y]⟩
  else X

theorem seg_eq {t} (p : 0 ≤ t) (q : t ≤ 1) :
    (seg X Y t).flag = X.flag.seg Y.flag (std t) := by simp [seg,p,q]

theorem cat (t) (p : 0 ≤ t) (q : t ≤ 1) :
    dist Z (seg X Y t) ^ 2 ≤
      (1-t)*dist Z X^2 + t*dist Z Y^2 - t*(1-t)*dist X Y^2 := by
  rw [dist_comm Z,dist_comm Z,dist_comm Z]
  have a := HasSt.of_up (K:=C.G.R) t
  have b := HasSt.one.sub a
  apply ((((seg X Y t).nd Z).pow 2).le
    (((b.mul ((X.nd Z).pow 2)).add (a.mul ((Y.nd Z).pow 2))).sub
      ((a.mul b).mul ((X.nd Y).pow 2)))).mpr
  rw [seg_eq X Y p q,Flag.nd,image]
  exact .of_le (d_seg_sq _ _ _ (up_nn p) (up_le q))

theorem joint (t) (p : 0 ≤ t) (q : t ≤ 1) :
    dist (seg X Y t) (seg Z W t) ^ 2 ≤ (1-t)*dist X Z^2 + t*dist Y W^2 := by
  have a := HasSt.of_up (K:=C.G.R) t
  apply ((((seg X Y t).nd (seg Z W t)).pow 2).le
    (((HasSt.one.sub a).mul ((X.nd Z).pow 2)).add (a.mul ((Y.nd W).pow 2)))).mpr
  rw [seg_eq X Y p q,seg_eq Z W p q,Flag.nd,image,image]
  exact .of_le (d_seg_diag_sq _ _ _ _ (up_nn p) (up_le q))
