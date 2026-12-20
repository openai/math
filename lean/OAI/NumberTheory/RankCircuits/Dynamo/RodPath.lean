module
public import OAI.NumberTheory.RankCircuits.Dynamo.Bend
public import OAI.NumberTheory.RankCircuits.Dynamo.Read

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

def join (x y : Rod V) (t : 𝕜) : Rod V := (x.1.seg y.1 t, x.2.seg y.2 t)

@[trop_unfold] abbrev mesh := QN 235

def distStep := (rQ 235)⁻¹
def frac (j : ℕˢ) := rn j * distStep
def path (x y : Rod V) (j : ℕˢ) := join x y (frac j)

@[legal] theorem legal_path : Legal (@path A V) := by unfold path join frac; legal

theorem distStep_small : distStep ≺ₐ[sharp] 1 ∧ 0 < distStep := by
  unfold distStep; trop

variable (x y : Rod V) {j : ℕˢ}

@[simp] theorem path_left : path x y 0 = x := by
  simp [path,join,frac,show rn 0 = 0 by xrtrop +cash]

@[simp] theorem path_right : path x y mesh = y := by
  have q : rn mesh = rQ 235 := by unfold rQ; xrtrop
  have a : frac mesh = 1 := by rw [frac,q,distStep]; xtrop
  simp [path,join,a]

theorem frac_range (k : j ≤ mesh) : 0 ≤ frac j ∧ frac j ≤ 1 := by
  have q : 0 ≤ rn j ∧ rn j ≤ rQ 235 := by unfold rQ; xrtrop +cash
  unfold frac distStep
  xtrop

theorem path_on (k : j ≤ mesh) :
    ∃ t : ℝˢ, 0 ≤ t ∧ t ≤ 1 ∧ path x y j = join x y (ρ t) := by
  -- clip representative
  have := frac_range k
  refine ⟨min 1 (max 0 (frac j).val),by rtrop,by rtrop,?_⟩
  unfold path
  congr 1
  rtrop

theorem frac_step (k : j+1 ≤ mesh) : frac (j+1) = frac j + distStep := by
  unfold frac
  rw [show rn (j+1) = rn j+1 by xrtrop +cash]
  ring

private theorem d_len {i} (a : i ≤ mesh) (b : j ≤ mesh) {D}
    (u : frac j = frac i + D) (p : 0 ≤ D) :
    (path x y i).1.d (path x y j).1 = D*x.1.d y.1 := by
  simp only [path,join]
  rw [Pt.d_seg_same _ _ (frac_range a).1 (frac_range a).2 (frac_range b).1 (frac_range b).2]
  cash

theorem d_step (k : j+1 ≤ mesh) :
    (path x y j).1.d (path x y (j+1)).1 = distStep*x.1.d y.1 :=
  d_len x y (by xrtrop +cash) k (frac_step k) distStep_small.2.le

theorem path_close (h : Aligned x y) (k : j+1 ≤ mesh) :
    Close sharp (path x y j).1 (path x y (j+1)).1 := by
  trop [h.base_bound,d_step x y k,distStep_small]

theorem path_straight (k : j+1+1 ≤ mesh)
    (a : ∀ i, i ≤ mesh → ∀ j, j ≤ mesh → Aligned (path x y i) (path x y j)) :
    Straight (path x y j) (path x y (j+1)) (path x y (j+1+1)) := by
  have l : j ≤ mesh := by xrtrop +cash
  have b : j+1 ≤ mesh := by xrtrop +cash
  refine ⟨a _ l _ k,a _ b _ l,a _ b _ k,?_⟩
  have g : frac (j+1+1) = frac j + 2*distStep := by rw [frac_step k,frac_step b]; ring
  rw [Pt.d_comm,d_step x y b,d_step x y k,d_len x y l k g (by cash [distStep_small])]
  xtrop

end OAI.NumberTheory.RankCircuits.Dynamo.RP
