module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundation
public import OAI.NumberTheory.Langlands.LatticeModifications.DropHomotopy
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! # Empty atlas has no Chow cohomology beyond constants -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

variable [BM (Space k)] [Biv (Space k)] [JetAcyclic p k n E] [Dome p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E] [DropHomotopy p k n E]
  {l : ℕ}

lemma uAtlas.pull_empty (hl : 0 < l) :
    Function.Surjective (A.pull (uAtlas p k σ ([] : List (Step n E)) l).toPt) := by
  let v : List (Step n E) := []
  let f := latSpace.F p k n 1 σ
  let z := latSpace.stdHom p k n E
  obtain ⟨X,i,k₀,p₀⟩ := obtain_pb (pb.snd (chain.src p k v) f) z
  obtain rfl := Subsingleton.elim k₀ X.toPt
  have ht : BHomotopy X.toPt :=
    ((BHomotopy.iso (chain.src p k ([] : List (Step n E)))).base (pb.isPullback ..)).base p₀
  obtain ⟨Y,j,e,q⟩ := obtain_pb (returnLeg.drop v l f (𝟙 _)) i
  have u : BHomotopy e :=
    ⟨_, _, (returnLeg.strong_orientDrop ..).base q, DropHomotopy.drop σ _ _ p₀ q⟩
  have b : Function.Bijective (A.pull Y.toPt) := (u.comp ht).bijective (.id _) (.id_vert _)
  intro α
  obtain ⟨β,h⟩ := b.surjective (A.pull j α)
  exact ⟨β, uAtlas.detect_std hl (q.paste_vert p₀) ((A.pull_comp ..).symm.trans h)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
