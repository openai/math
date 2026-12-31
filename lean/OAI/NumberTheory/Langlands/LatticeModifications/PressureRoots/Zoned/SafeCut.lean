module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Zoning
public import OAI.NumberTheory.Langlands.LatticeModifications.CutMild

/-! # Using the sampler cutting hypothesis to discharge OpenWall -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open AG Wall Ordnance Sampling

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}
  {C : X.farm.Crop} {I : Set C.ι} {L : EPicR X.farm.special.gd}

lemma Zoned.safe_at (z : Zoned X C)
    (w : ∀ x ∈ district X C I, L ∈ X.farm.special.gd.weakAt x) :
    Safe X C I L where
  contains d covers := by
    apply OpenWall.seen
    refine Rig.tested_iff.mpr ?_
    rw [z.zone]
    rintro x ⟨i,hi,e⟩
    exact w x ⟨i,covers i hi,e⟩
  load i hi := z.honest.load_nonneg (fun x e => w x ⟨i,hi,e⟩)

theorem Zoned.safe_cut (z : Zoned X C)
    {s : X.farm.special.gd.Pixel} (sub : district X C I ⊆ s.set)
    {r : ℕ} {n : ℤ} {H : Hasse s r}
    (h : H.Proper n) (eq : H.line = EPicR.pull s.map L) :
    Safe X C I L :=
  z.safe_at (fun _ hx => h.weakAt eq (sub hx))

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
