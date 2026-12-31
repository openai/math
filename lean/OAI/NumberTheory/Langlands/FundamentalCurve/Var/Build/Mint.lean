module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Chip


/-!
# Casting new chips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable {α β : Type} [Fintype α] [Fintype β]

variable {b : Bool}

def charge (p : α → Ray T b) (i : Tick) := ∑ j, (p j).cost i

lemma charge_nn (p : α → Ray T b) (i) : 0 ≤ charge p i := Finset.sum_nonneg fun _ _ ↦ Ray.cost_nn ..

def mintWidth (k : ℝ) (p : α → Ray T b) (i : Tick) :=
  max (k + charge p i - i.δ) i.δ

lemma mint_pos (k : ℝ) (p : α → Ray T b) (i) : 0 < mintWidth k p i :=
  i.pos.trans_le (le_max_right ..)

@[instance_reducible]
def mintSpread (p : α → Ray T true) : Chip T α where
  many := true
  k := 1
  unit _ := rfl
  ray := p
  face := some 1
  over := by simp [eq_comm]
  w := mintWidth 1 p
  pos _ := mint_pos ..
  raw := by
    filter_upwards [fine.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i l
    apply max_eq_left
    change i.δ ≤ _ + charge p i - i.δ
    linarith [charge_nn p i]
  amp _ := 1
  bonus := 1
  limit := tendsto_const_nhds

section
variable {p : α → Ray T false} (live : Tendsto (charge p) later atTop)
include live

lemma mint_basic (k : ℝ) : Tendsto (fun i ↦ k + charge p i - i.δ) later atTop := by
  apply tendsto_atTop.mpr
  intro u
  filter_upwards [tendsto_atTop.mp live (u+1-k), fine.eventually (ge_mem_nhds zero_lt_one)]
    with i l h
  linarith

lemma mint_grows (k : ℝ) : Tendsto (mintWidth k p) later atTop :=
  tendsto_atTop_mono (fun _ ↦ le_max_left ..) (mint_basic live k)

@[instance_reducible]
def mintActive {k v : ℝ} (l : k ≤ v) (pos : 0 < v) : Chip T α where
  many := false
  k := k
  unit := by simp
  ray := p
  face := some v
  over := by rintro _ ⟨⟩; exact ⟨pos.le, l⟩
  w := mintWidth k p
  pos _ := mint_pos ..
  raw := by
    filter_upwards [tendsto_atTop.mp (mint_basic live k) 1, fine.eventually (ge_mem_nhds zero_lt_one)]
      with i g h
    exact max_eq_left (h.trans g)
  amp _ := 1
  bonus := 1
  limit := tendsto_const_nhds

end

@[instance_reducible]
def passive (T : System t) (α : Type) [Fintype α] {v : ℝ} (h : 0 < v) : Chip T α where
  many := false
  k := v
  unit := by simp
  ray _ := 0
  face := none
  over := by simp
  w _ := v
  pos _ := h
  raw := by simp
  amp _ := 1
  bonus := 1
  limit := tendsto_const_nhds

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
