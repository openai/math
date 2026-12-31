module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Furnace
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provender
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Repast
import Mathlib.Topology.Algebra.Ring.Real

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry

open Wall Ordnance Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {p : Pantry A} {b : Buffet} {o : Oven p.I}
    {m : p.V → ℝ} {u : ℝ}
    {Z C E : Type*} [TopologicalSpace Z]
    [Lattice C] [Ranked C] [Lowers C] [OrderBot C]
    [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
    {F : Surface Z C} {G : Surface Z E} {D : Set Z}
    {harvest loss : ℝ}
    {U : p.r.Labels}
    {M : Type*} [Lattice M] [Ranked M] [Lowers M]
    {dat : Surface Z M} {abroad : Set Z} {snow : ℝ → Set Z}

private lemma tiny : ∃ᶠ x in 𝓝[>] 0, Till.Cash x := by
  intro h
  obtain ⟨b,hb,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨q,x,y⟩ := exists_rat_btwn (show 0 < b from hb)
  exact sub ⟨x,y⟩ (.cast q)

public theorem Range.hungry (r : p.Range o b) (g : p.Good)
    (l : p.Loaded o) (c : p.Close m b.δ) (w : p.Wells U b.τ loss)
    (fire : b.Fired p o.tension m U F G dat abroad snow harvest) :
    ∃ᶠ ρ in 𝓝[>] 0, ∃ a : Roast Z (Buffet.Slots p), a.E ⊆ abroad ∧
      b.Nourished F G harvest loss ρ a ∧ b.Priced dat G snow ρ a := by
  have t : Tendsto (fun x => A.depth * x) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [ContinuousWithinAt] using! (continuous_const.mul continuous_id
        (f := fun _ => A.depth)).continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (mem_of_superset self_mem_nhdsWithin (fun _ h => mul_pos A.positive h))
  intro h
  obtain ⟨u,cu,left,right,no⟩ :=
    (tiny.and_eventually ((r.repast g l c w F G harvest).and (fire.and (t.eventually h)))).exists
  obtain ⟨Y,⟨e,P,chant,bake⟩,price⟩ := ((left cu).and_eventually (right cu)).exists
  obtain ⟨D,f,sub,hf,ask⟩ := price e
  exact no ⟨P.roast D f,sub,bake D f hf,ask P chant _ (bake D f hf)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
