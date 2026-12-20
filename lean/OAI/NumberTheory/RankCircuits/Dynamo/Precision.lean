/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Principle
public import OAI.NumberTheory.RankCircuits.Dynamo.Chip
public import OAI.NumberTheory.RankCircuits.Dynamo.Primitive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def rQ (i : ℕ) : 𝕜 := ρ (chip i)

@[trop_trigger rQ] theorem rQ_est (i : ℕ) : 1 ≺ rQ i ∧ 0 < rQ i := by
  unfold rQ; rtrop

@[trop_nat_chain rQ] theorem rQ_gap {i j} (h : i < j) :
    1 ≺ₐ[rQ i] rQ j := by
  unfold rQ; rtrop [chip_gap h]

@[trop_unfold] abbrev Close {A : Arena topS} {V : A.Obj} (s : 𝕜) (X Y : V.Pt) :=
  X.d Y ≺ₐ[s] 1

variable {A : Arena topS} {V : A.Obj} {s : 𝕜} {X Y Z X' Y' : V.Pt}

namespace Close

@[refl] theorem refl (X : V.Pt) : Close s X X := by
  unfold Close; rw [Pt.d_self]; trop

@[symm] theorem symm (h : Close s X Y) : Close s Y X := by
  unfold Close; rw [Pt.d_comm]; exact h

theorem trans (h : Close s X Y) (k : Close s Y Z) : Close s X Z := by
  trop [X.d_triangle Y Z]

theorem d (h : Close s X X') (k : Close s Y Y') : X.d Y =ₐ[s] X'.d Y' := by
  trop [X.abs_d_sub_pair X' Y Y']

theorem side (h : Close s X X') (Y : V.Pt) : X.d Y =ₐ[s] X'.d Y :=
  h.d (Close.refl Y)

theorem sq (h : Close s X X') (k : Close s Y Y') (b : X.d Y ≼ₐ[s] 1) :
    X.d Y ^ 2 =ₐ[s] X'.d Y' ^ 2 := by xtrop [h.d k]

theorem seg (h : Close s X X') (k : Close s Y Y') {t} (p : 0 ≤ t) (q : t ≤ 1) :
    Close s (X.seg Y t) (X'.seg Y' t) := by
  trop [X.d_seg_diag Y X' Y' p q]

theorem of_short {t} (p : 0 ≤ t) (q : t ≤ 1) (b : X.d Y ≼ₐ[s] 1)
    (l : X.d Z ≤ₐ[s] t*X.d Y) (r : Y.d Z ≤ₐ[s] (1-t)*X.d Y) :
    Close s (X.seg Y t) Z := by
  have l2 : (1-t)*X.d Z ^ 2 ≤ₐ[s] (1-t)*(t*X.d Y)^2 := by
    xtrop [X.d Z + t*X.d Y,X.d Z - t*X.d Y]
  have r2 : t*Y.d Z ^ 2 ≤ₐ[s] t*((1-t)*X.d Y)^2 := by
    xtrop [Y.d Z + (1-t)*X.d Y,Y.d Z - (1-t)*X.d Y]
  xtrop [X.d_seg_sq Y Z p q,(1-t)*(t*X.d Y)^2,t*((1-t)*X.d Y)^2]

end Close

theorem ascend_approx {F : ℕˢ → 𝕜} (l : Legal F) {n : ℕˢ} (m : topS.Mod n)
    (b : ρ n ≼ₐ[s] 1)
    (step : ∀ i < n, F i ≤ₐ[s] F (i+1)) :
    F 0 ≤ₐ[s] F n := by
  by_cases pos : 0 < n
  · obtain ⟨i,h,k⟩ := step_exists l pos m
    have nn : 0 ≤ ρ n := by xrtrop +cash
    trop [step i h]
  · rw [show n = 0 by xrtrop +cash]; trop

end OAI.NumberTheory.RankCircuits.Dynamo
