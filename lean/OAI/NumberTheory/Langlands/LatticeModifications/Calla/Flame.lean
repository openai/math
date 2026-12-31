module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Hot
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Race
import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Compare

/-!
# Nested flights
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Supply

open Filter Terrain

variable {I : Type} {U : UFrame I}
variable {A : Badges} {z : I → Badge → ℕ}
variable {f : Face}

private lemma faster {a b : Badge}
    (h : Later U (fun i => z i b) (fun i => z i a)) : Faster U z a b :=
  faster_of_zoom (fun f => (h f).mono fun _ u => u.le)

namespace Nest
variable (n : Nest U A z)
include n

private lemma cmp (a) (ha : a ∈ A) (b) (hb : b ∈ A) (hne : a ≠ b) :
    Faster U z a b ∨ Faster U z b a := by
  rcases n.sep a ha b hb with s | s | s
  · exact same_zoom_compares (n.requests _ ha) (n.requests _ hb) hne (congrFun s)
  · exact .inr (faster s)
  · exact .inl (faster s)

lemma onFace (sub : A.face ⊆ f) : On U f A z where
  face := sub
  flight :=
    { big := fun b hb => bigMicro_zoomMicro (n.big b hb)
      royal := Royal.canonical (fun b hb => bigMicro_zoomMicro (n.big b hb)) (fun _ _ => rfl)
      compare := fun a ha b hb _ => n.cmp a ha b hb }

lemma hot (c : Core A) (ne : A.Nonempty) : Hot U A z := by
  obtain ⟨a,h⟩ : ∃ a, Fast U A z a := exists_fastestChip ne n.cmp
  obtain ⟨_,_,_,_,_,rfl⟩ := c a h.1
  exact ⟨_,_,_,_,_,h⟩

end Nest

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
