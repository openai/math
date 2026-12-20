module
public import OAI.NumberTheory.RankCircuits.Rich.Stable
public import OAI.NumberTheory.RankCircuits.Rich.Box
public import OAI.NumberTheory.RankCircuits.Flags.Loss
public import OAI.NumberTheory.RankCircuits.NSA.Solo

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
variable {g : Scale} {A : Arena g}

open StableMin
variable {V : A.Obj}

def bseg {a : g.R} (t : g.R) (x y : {z : V.Pt // z.box a}) :
    {z : V.Pt // z.box a} :=
  ⟨x.val.seg y.val t,x.2.seg y.2 t⟩

/-- Minimize max of loss discrepancy and squared distance. -/
theorem Loss.epi_min [A.BoxStock] (L : Loss V) (y : V.Pt) (r a : g.R) (p : 0 ≤ a) :
    ∃ x : V.Pt, x.box a ∧ ∀ z : V.Pt, z.box a →
      max (L x - r) (x.d y ^ 2) ≤ max (L z - r) (z.d y ^ 2) := by
  let α := {z : V.Pt // z.box a}
  have m : Minimum (fun (_ : Probe.solo) (x : α) => max (L x.1 - r) (x.1.d y ^ 2)) := by
    refine Stable.minimum (w:=bseg) (Cost.join ?_ (Cost.stable ?_))
      (by unfold bseg; legal) (stocked_box _ _ (by legal) (by legal) (fun _ => p))
    · refine ⟨⟨fun _ t h k x z => ?_,by legal⟩,by rich⟩
      simp only [bseg]
      linarith [L.convex x.val z.val h k]
    · refine ⟨⟨fun _ t h k x z => ?_,by legal⟩,by rich⟩
      simpa [bseg] using x.1.d_seg_diag_sq z.1 y y h k
  obtain ⟨x,_,b⟩ := m
  exact ⟨_,(x (std .unit)).2,fun _ h => b _ ⟨_,h⟩⟩

end OAI.NumberTheory.RankCircuits.Arena
