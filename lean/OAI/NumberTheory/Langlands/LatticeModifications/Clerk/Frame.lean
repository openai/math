module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope

/-! Calendar frame at any aperture scope. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk
open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Ω : Worth.Mask S} (T : LongBridge.Scope (Worth.mass Ω) Ω)

def frame : Ministry.Frame Ω T.R where
  n t := t.1
  mask _ m := T.cell m
  area _ m := Worth.mass Ω (T.cell m)
  pos _ m := T.cell_pos m

lemma frame_good : (frame T).Good :=
  ⟨fun _ _ => rfl,T.season,T.in_bits⟩

lemma frame_bounded : (frame T).Bounded := by
  refine ⟨Worth.mass Ω Ω,.of_forall fun t => ?_⟩
  let : Fintype (T.R.M t) := Fintype.ofFinite _
  rw [tsum_fintype]
  exact (T.sum_mass t).le

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
