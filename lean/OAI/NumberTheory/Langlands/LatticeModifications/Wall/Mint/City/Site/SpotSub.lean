module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Changing the spot by inclusion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} {i : C.Site}

namespace Site

variable {z t : i.Q.Pixel} (h : t ≤ z)

def zoom : (i.spot t).Map (i.spot z) :=
  ⟨_,z.liftMap t.reduced t.map (fun p => GD.Pixel.le_iff.mp h (t.mem p)),fun p hp => by
    change ptMap z.inc (ptMap _ _) ∈ i.view.cap at hp
    rw [← ptMap_comp] at hp
    exact hp⟩

lemma zoom_far : (zoom h).trans (i.far z) = i.far t := rfl

variable [Finite σ]

lemma zoom_match {n x P} (m : (i.spot z).Match (i.Q.value z) n x P) :
    (i.spot t).Match (i.Q.value t) n ((zoom h).kPull x) P := by
  convert m.pull (zoom h) using 1
  refine LinearMap.ext (fun v => ?_)
  exact EPicR.pull_comp (zoom h).map z.map (i.Q.H v)

end Site
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
