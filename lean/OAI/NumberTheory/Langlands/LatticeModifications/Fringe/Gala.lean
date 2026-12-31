module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Transpose
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Vest
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.AtlasVote
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Standard.Schedule

/-!
# Relative determinant
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
  [IsAlgClosed k] [ChartedAPI k] [AmpleAPI] [Grass.API] [DropAPI p k] [ProperDescent k]

lemma teamLaw : TeamLaw p k := by
  intro n X G s _ _ L M near le
  let f := Vest.proj L
  apply atlas_team f (Vest.zar L).fpqc
  let u := G.restrictMap f
  have := restrict_perfect (p := p) G f
  let v := Vest.vest L u
  apply transpose v.reg
  have b : Bond L M := ⟨near,le⟩
  exact Standard.team (fun _ _ => v.std) ((b.pull u).gauge v.reg)

theorem gala : RelPicAPI p k := (teamLaw p k).api

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
