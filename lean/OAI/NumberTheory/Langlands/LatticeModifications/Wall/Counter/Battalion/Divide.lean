module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Pixel

/-! # Dividing an extent between pixels -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
open Collapse Lab

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {B : Battalion S σ} [B.Rich] {i : B.I}

lemma later_divide {d a b : (B.q i).E} (h : Dom d (a+b)) :
    Later i (fun j f => ∃ x y, f.depth d = x+y ∧
      (B.q j).extent x ⊆ (B.q j).extent (f.depth a) ∧
      (B.q j).extent y ⊆ (B.q j).extent (f.depth b)) := by
  obtain ⟨n,r,h⟩ := h
  refine (later_fuse d (n • a)).mono ?_
  rintro j f ⟨x,y,z,e,k,u⟩
  have v := congrArg f.depth h
  rw [smul_add,map_add,map_add,e,k, add_assoc, add_assoc] at v
  have cancel {z w : (B.q j).E} (c : x+z = x+w) : z = w := by
    have g := congrArg (B.q j).costs.eCost c
    rw [map_add,map_add] at g
    exact (B.healthy j).full.eCost_inj (add_left_cancel g)
  have w := cancel v
  refine ⟨x,y,e,?_,?_⟩
  · rw [← dom]
    exact ⟨n,z,by rw [← k,map_nsmul]⟩
  intro p m
  have g : p ∈ (B.q j).extent (y + f.depth r) := by
    rw [(B.healthy j).extent_add]; exact .inl m
  rw [w,(B.healthy j).extent_add] at g
  rcases g with g | g
  · exact (Set.disjoint_left.mp ((apart_iff (B.sees j)).mp u) m g).elim
  rw [map_nsmul] at g
  exact dom.mp ⟨n,0,add_zero _⟩ g

lemma later_divide_pixel [AG.GD.FloorAPI R.k] {d : (B.q i).E} {s t : (B.q i).Pixel}
    (h : (B.q i).extent d ⊆ s.set ∪ t.set) :
    Later i (fun j f => ∃ x y, f.depth d = x+y ∧
      (B.q j).extent x ⊆ f.region s.set ∧
      (B.q j).extent y ⊆ f.region t.set) := by
  refine ((later_pixel s).and (later_pixel t)).bind ?_
  rintro j f ⟨⟨a,u⟩,⟨b,v⟩⟩
  have l : Dom (f.depth d) (a+b) := by
    rw [dom,f.extent_depth,(B.healthy j).extent_add,← u,← v,← f.region_union]
    exact f.region_mono h
  refine (later_divide l).mono ?_
  intro k g e
  simpa only [Move.comp_depth,Move.comp_region,u,v,Move.extent_depth] using e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion
