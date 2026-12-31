module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.ValidStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Slab

/-!
# An oriented tie
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type}

structure Tie (F : Family D) (z : Vec I) where
  pp : 0 < period D
  x : I
  y : I
  d : x ≠ y
  xi : z x = 1
  yj : z y = 1

namespace Tie

variable {F : Family D} {z : Vec I} (t : Tie F z)

def swap : Tie F z := ⟨t.pp,t.y,t.x,t.d.symm,t.yj,t.xi⟩

@[simp] theorem swap_swap : t.swap.swap = t := rfl
@[simp] theorem swap_x : t.swap.x = t.y := rfl
@[simp] theorem swap_y : t.swap.y = t.x := rfl

def slip (c : ℝ) : Label D I := slab F t.pp t.d 0 c

variable {c : ℝ}

@[simp] theorem i (c) : (t.slip c).i = t.x := rfl
@[simp] theorem j (c) : (t.slip c).j = t.y := rfl

theorem spec (h : 0 ≤ c) : Slab (t.slip c) 0 c :=
  slab_spec _ _ _ ⟨1,time_one⟩ h

theorem zero (h : c ≤ 0) : (t.slip c).f = 0 := by
  simp [slip,slab,Label.edge,max_eq_right h]
  rfl

theorem mono {a b} (h : a ≤ b) : (t.slip a).f ≤ (t.slip b).f := by
  unfold slip slab
  simp only [Label.edge]
  intro x
  by_cases k : x ∈ slice 0
  · rw [indicator_of_mem k,indicator_of_mem k]
    exact div_le_div_of_nonneg_right (max_le_max h le_rfl) t.pp.le
  · simp [k]

theorem rev (h : 0 ≤ c) : (t.slip c).rev = t.swap.slip c :=
  Slab.unique (by simpa using (t.spec h).rev) (t.swap.spec h) rfl rfl

theorem dose_slip {a} (ha : 0 ≤ a) (h : 0 ≤ c) :
    dose a (t.slip c) = t.slip (a*c) :=
  ((t.spec h).dose ha).unique (t.spec (mul_nonneg ha h)) rfl rfl

theorem plus {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (t.slip (a+b)).f = (t.slip a).f + (t.slip b).f := by
  rw [(t.spec ha).shape,(t.spec hb).shape,(t.spec (add_nonneg ha hb)).shape]
  ext d
  by_cases h : d ∈ slice 0 <;> simp [h,add_div]

variable {L : Type} [Lattice L] [Ranked L] {A : Label D I → RMap L} {u : L}

theorem pre {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (v : Legal u A) :
    (A (t.slip (a+b))).pre u = (A (t.slip b)).pre ((A (t.slip a)).pre u) := by
  let f := (t.slip a).f
  let g := (t.slip b).f
  have s := (t.slip (a+b)).test
  rw [i,j,t.plus ha hb] at s
  rw [show t.slip (a+b) = ⟨_,_,_,s⟩ from Label.ext rfl rfl (t.plus ha hb)]
  exact v.add t.x t.y f g (t.slip a).test (t.slip b).test s

end Tie
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
