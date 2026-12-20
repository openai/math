module

public import OAI.NumberTheory.RankCircuits.Marker.Packet
public import OAI.NumberTheory.RankCircuits.Grid.Real
public import OAI.NumberTheory.RankCircuits.Leaf.Gibbs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous
open Leaf

section Standard

variable {n : ℕ}

/-- Real representative. -/
def Covers (z : ZMod n) (x : ℝ) : Prop :=
  ∃ i : ℤ, z = i ∧ x = i

theorem covers_lift (z : ZMod n) : Covers z (torLift z) :=
  ⟨_,z.coe_valMinAbs.symm,rfl⟩

namespace Covers
variable {z z' : ZMod n} {x x' : ℝ}

theorem zero : Covers (0 : ZMod n) 0 := ⟨0, by simp⟩
theorem neg (h : Covers z x) : Covers (-z) (-x) :=
  let ⟨i,oz,ox⟩ := h; ⟨-i, by simp [oz,ox]⟩

theorem add (h : Covers z x) (h' : Covers z' x') : Covers (z+z') (x+x') := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,rfl,rfl⟩ := h'
  exact ⟨i+j, by simp⟩

theorem sub (h : Covers z x) (h' : Covers z' x') : Covers (z-z') (x-x') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add h'.neg

theorem mul (h : Covers z x) (h' : Covers z' x') : Covers (z*z') (x*x') := by
  obtain ⟨i,rfl,rfl⟩ := h
  obtain ⟨j,rfl,rfl⟩ := h'
  exact ⟨i*j, by simp⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ZMod n} {g : ι → ℝ}
    (h : ∀ i, Covers (f i) (g i)) :
    Covers (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  choose v p q using h
  exact ⟨∑ i ∈ s, v i, by simp [p,q]⟩

theorem small (h : Covers z x) (b : |x| < n / 2) : torLift z = x := by
  have : NeZero n := ⟨fun e => by rw [e] at b; norm_num at b; exact (abs_nonneg _).not_gt b⟩
  obtain ⟨i,oz,rfl⟩ := h
  unfold torLift
  congr 1
  rw [ZMod.valMinAbs_spec]
  have lo : -(n : ℝ) < i*2 := by linarith [(abs_lt.mp b).1]
  have hi : (i:ℝ)*2 ≤ n := by linarith [(abs_lt.mp b).2]
  exact ⟨oz, by exact_mod_cast lo, by exact_mod_cast hi⟩

end Covers
end Standard

variable {n : ℕˢ}

@[internal] def Wrap (z : HZMod n) (x : ℝˢ) : Prop := ★(Covers z x)
@[internal] def center (z : HZMod n) : ℝˢ := ★(torLift z)

theorem wrap_center (z : HZMod n) : Wrap z (center z) := by
  standardize; exact covers_lift z

theorem Wrap.small {z : HZMod n} {x : ℝˢ} (h : Wrap z x)
    (b : |x| < n / 2) : center z = x := by
  standardize with h b; exact h.small b

variable {I : Obj}

@[internal] def unwind (z : I ⟶ᵢ HZMod n) : I ⟶ᵢ ℝˢ :=
  ★(fun i => torLift (z i))

theorem unwind_small [HIdx I] {z : I ⟶ᵢ HZMod n} {x : I ⟶ᵢ ℝˢ}
    (h : ∀ i, Wrap (z i) (x i))
    (b : hvnorm x < n / 2) :
    unwind z = x := by
  apply arr_ext; intro i
  have : unwind z i = center (z i) := by standardize; rfl
  exact this.trans ((h i).small ((entry_le_hvnorm x i).trans_lt b))

open Matrix in
theorem covers_stir {n : ℕ} {ι κ : Type*} [Fintype ι]
    (A : Matrix κ ι ℤ) {z : ι → ZMod n} {x : ι → ℝ}
    (h : ∀ i, Covers (z i) (x i)) (i : κ) :
    Covers (stir A z i) ((Frames.zm A *ᵥ x) i) := by
  refine Covers.sum (s:=Finset.univ) (fun j => ?_)
  rw [zsmul_eq_mul]
  exact Covers.mul ⟨_,rfl,rfl⟩ (h j)

end OAI.NumberTheory.RankCircuits.Ramp
