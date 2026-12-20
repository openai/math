module
public import OAI.NumberTheory.RankCircuits.Dynamo.ArcFlux

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

open ArcFlux

/-- Arc competitor and hot witness Z. Symbolic step target h0,
speed/force budget δ² (in squared-distance units), initial loss
radius r. -/
structure Benchmark (K : ℕˢ) (t : ℝˢ) (X Y : ℕˢ → V.Pt)
    (Z : V.Pt) (h0 δ r : 𝕜) : Prop where
  short : K ≤ spanMax
  law : v.ArcLaw K t X
  legal_Y : Legal Y
  h0_nonneg : 0 ≤ h0
  δ_nonneg : 0 ≤ δ
  left : Y 0 = X 0
  right : Y K = X K
  hot (j) : j ≤ K → rn j * h0 ≤ Z.d (X j) + r
  start : Z.d (X 0) ≤ r
  speed (j) : j < K → (Y j).d (Y (j+1))^2 ≤ h0^2 + δ^2
  charge (j) : 1 ≤ j → j < K → v.force (t - j*tick) (Y j) ≤ δ^2

namespace Benchmark

variable {v} {K : ℕˢ} {t : ℝˢ} {X Y : ℕˢ → V.Pt} {Z : V.Pt} {h0 δ r : 𝕜}
  (h : v.Benchmark K t X Y Z h0 δ r)

def inventory (_ : v.Benchmark K t X Y Z h0 δ r) (a : 𝕜) (j : ℕˢ) :=
  h0 * (Z.d (X j) + r - rn j * h0) + a * (X j).d (Y j)

def flow (a : 𝕜) (j : ℕˢ) :=
  wire j * (credit X Y j (j+1) - h.inventory a j) + rn j * (3 * δ^2)


theorem legal_flow (a) : Legal (h.flow a) := by
  have x : Legal X := h.law.legal_f
  have y : Legal Y := h.legal_Y
  unfold flow inventory credit; legal

variable {a : 𝕜} (pa : 0 ≤ a) (sa : a ≤ δ)
include h pa

theorem inventory_nonneg {j} (jj : j ≤ K) : 0 ≤ h.inventory a j := by
  cash [h.hot j jj,h.h0_nonneg] unfold [inventory]

omit pa in
private theorem credits {j} (lo : 1 ≤ j) (hi : j ≤ K) :
    -(2 * δ^2) ≤ wire (j-1) * credit X Y j (j-1) + wire j * credit X Y j (j+1) := by
  rcases hi.eq_or_lt with eq|k
  · rw [eq,credit_eq h.right,credit_eq h.right]; cash
  refine le_trans ?_ (h.law.credits Y lo k)
  cash [h.charge j lo k]

include sa

private theorem edge_stock {j} (jj : j < K) :
    credit X Y j (j+1) + credit X Y (j+1) j ≤
      δ^2 + h.inventory a j - h.inventory a (j+1) := by
  have b := credit_pair X Y j (j+1)
  unfold inventory
  rw [show rn (j+1) = rn j + 1 by xrtrop +cash [h.short]]
  have s := sq_nonneg ((X j).d (Y j) - (X (j+1)).d (Y (j+1)) + a)
  xtrop [h.speed j jj,h.h0_nonneg,Z.d_triangle (X j) (X (j+1)),
    sq_nonneg ((X j).d (X (j+1))-h0)]


theorem step {j} (jj : j < K) : h.flow a j ≤ h.flow a (j+1) := by
  have jk : j+1 ≤ K := by xrtrop +cash
  have k := h.credits (by xrtrop +cash) jk
  rw [show j+1-1 = j by xrtrop +cash] at k
  unfold flow
  rw [show rn (j+1) = rn j + 1 by xrtrop +cash [h.short]]
  xtrop [h.edge_stock pa sa jj,h.inventory_nonneg pa jk,
    wire_anti (show j ≤ j+1 by xrtrop +cash)]

theorem lower {j} (jk : j ≤ K) : -(2 * r * h0) ≤ h.flow a j := by
  refine le_trans ?_ ((h.legal_flow a).ascend (by xrtrop +cash [h.short])
    (fun i b => h.step pa sa (b.trans_le jk)))
  rw [flow,credit_eq h.left,inventory,h.left,Pt.d_self,show rn 0 = 0 by xrtrop +cash]
  xtrop [h.start,h.h0_nonneg]

theorem upper {j} (jk : j ≤ K) : h.flow a j ≤ rn K * (3 * δ^2) := by
  have l : Legal (h.flow a) := h.legal_flow a
  have k := Legal.ascend (f:=fun i => h.flow a (j+i)) (by legal)
    (n:=K-j) (by xrtrop +cash [h.short])
    (fun i b => by rw [← add_assoc]; exact h.step pa sa (by xrtrop +cash))
  rw [add_zero, show j+(K-j)=K by xrtrop +cash] at k
  refine k.trans ?_
  rw [flow,credit_eq h.right]
  xtrop [h.inventory_nonneg pa (le_refl K)]


omit pa sa in
theorem close {j} (jk : j ≤ K) :
    δ * (X j).d (Y j) ≤ 10 * (2*r*h0 + rn K * (3 * δ^2)) := by
  have eq : h.flow 0 j - h.flow δ j = wire j * (δ * (X j).d (Y j)) := by
    unfold flow inventory; ring
  xtrop [h.δ_nonneg,h.upper le_rfl h.δ_nonneg jk,h.lower h.δ_nonneg le_rfl jk,
    wire_lower (jk.trans h.short)]

end Benchmark
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
