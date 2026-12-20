/- Changed for OAI.NumberTheory.EllipticRank: identification. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Iso
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open Square Igneous

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

/-- Here the arenas at Sharp and High simply differ in observation scale;
after adjusting that scale, the identification is definitional. -/
def into : z.Zg.Pt → z.High.Pt := fun x => x

@[legal] theorem legal_into : Legal z.into := by unfold into; legal

theorem embeds_into : Arena.Embeds z.into :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun _ => rfl⟩

end OAI.NumberTheory.RankCircuits.Archive
