module

public import OAI.NumberTheory.Langlands.TriCat.Thick
public import OAI.NumberTheory.Langlands.TriCat.StableOrth
public import OAI.NumberTheory.Langlands.TriCat.TriShift

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat


open CategoryTheory Limits

variable {C : TriCat}

/-- Left orthogonal in all degrees. -/
theorem thick_orth_target (Y : C) :
    C.Thick (fun X => ∀ n, Subsingleton (X ⟶ C.shift Y n)) := by
  have s : C.Stable (fun X => ∀ n (f : X ⟶ C.shift Y n), f = 0) := by
    refine .of_susp (fun _ _ => (isZero_zero _).eq_of_src ..) ?_
      (fun t h k n => t.left (h n) (k n))
    intro _ _ h
    exact ⟨fun e n => (h.hom_zero (C.susp_shift Y n)).mp (e _),
      fun e n => (h.hom_zero (C.susp_shift' Y n)).mpr (e _)⟩
  refine ⟨s.congr (fun _ => ⟨fun e n => ⟨fun f g => (e n f).trans (e n g).symm⟩,
    fun e n f => (e n).allEq f 0⟩), ?_⟩
  intro X Z r h n
  constructor
  intro f g
  have e := (h n).allEq (r.r ≫ f) (r.r ≫ g)
  rw [← Category.id_comp f,← Category.id_comp g,← r.retract,Category.assoc,e,Category.assoc]

end OAI.NumberTheory.Langlands.TriCat
