module

public import OAI.NumberTheory.Langlands.AF.GenerationDef
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Naturality of PP pairs
-/

public section

namespace OAI.NumberTheory.Langlands

variable {C D E : Ac} [Abel D] [Abel E] {X Y Z : C}

theorem AF.Exact.sub_preRange {F : AF D E} (hf : F.Exact)
    (i : AF C D) (f : Mor X Z) (g : Mor Y Z) :
    F.sub (i.preRange f g) = (i.seq F).preRange f g := by
  rw [AF.preRange, hf.sub_pull, hf.sub_range]
  rfl

theorem AT.sends_preRange {F G : AF C D} (a : AT F G) (f : Mor X Z) (g : Mor Y Z) :
    (a.app X).Sends (F.preRange f g) (G.preRange f g) := by
  rintro x ⟨y, h⟩
  refine ⟨a.app Y y, ?_⟩
  rw [← Mor.seq_apply, ← Mor.seq_apply _ _ x, ← a.natural, ← a.natural,
    Mor.seq_apply, Mor.seq_apply, h]

namespace AF

variable {i : AF C D} {F G : AF D E}

/-- A natural transformation on generators respects subobjects. -/
theorem Generates.sends (hi : i.Generates) (hf : F.Exact) (hg : G.Exact)
    (a : AT (i.seq F) (i.seq G)) (p : Sb (i X)) :
    (a.app X).Sends (F.sub p) (G.sub p) := by
  obtain ⟨_, _, f, g, rfl⟩ := hi.present p
  rw [hf.sub_preRange, hg.sub_preRange]
  exact a.sends_preRange _ _

end AF
end OAI.NumberTheory.Langlands
