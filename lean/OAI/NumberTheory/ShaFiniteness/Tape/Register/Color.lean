module

public import OAI.NumberTheory.ShaFiniteness.Tape.Register.Palette
public import OAI.NumberTheory.ShaFiniteness.Direct.Project

/-!
# Coloring the tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Tape

open Stage Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D}

variable (t : Tape S) [t.Register] [t.Saturation]

theorem colors : t.Colors where
  exists_color q {w m} hw hm := by
    let : NeZero m := ⟨hm.ne'⟩
    let b := t.palette q hw m
    refine ⟨{ proj := b.proj
              ortho := b.proj_mul_proj
              sum := b.sum_proj
              rank := fun i => ?_
              cheap := fun i _ h => (b.split_proj _).mp (t.palette_split q hw h) i
              commute := ?_
              shift := ?_
              speed := ?_ }⟩
    · rw [b.range_proj]
      exact t.len_cell q hw m _
    · intro i f hf hc
      exact b.commute_proj id Function.injective_id
        (fun _ => t.band_spread q _ _ hf (by simpa)) i
    · intro i j h
      have e : j = i + Fin.ofNat m 1 := Fin.ext (h.trans (Nat.add_mod_mod ..).symm)
      rw [e]
      exact b.commute_proj (· + Fin.ofNat m 1) (add_left_injective _)
        (fun k => (t.palette_shift q hw k).le) i
    · intro f k hf hc i j h
      have sub : (t.act f).map (b.block i) ≤ (b.proj j).ker := by
        refine t.palette_speed q hw hf hc i fun a ha x hx => Hom.mem_ker.mpr (b.proj_off hx ?_)
        exact fun he => h a ha (congrArg Fin.val he.symm)
      exact Hom.ext fun x => Hom.mem_ker.mp (sub ((t.act f).map_mem (b.proj_mem i x)))

end OAI.NumberTheory.ShaFiniteness.Tape
