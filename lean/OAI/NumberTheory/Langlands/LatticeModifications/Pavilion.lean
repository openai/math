module

public import OAI.NumberTheory.Langlands.TwistPQ
public import OAI.NumberTheory.Langlands.AG.Gr.Pavilion
public import OAI.NumberTheory.Langlands.AG.Grass.API

import OAI.NumberTheory.Langlands.LatticeModifications.Vine
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Port
import OAI.NumberTheory.Langlands.LatticeModifications.JetStadium
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Twists of the standard atlas
-/

open CategoryTheory
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} {k : Type} [Field k]
    [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E]
    (σ : Equiv.Perm E) (w : List (Step n E))

namespace uAtlas
open Orbits.Port

variable (p k)

private lemma pavilion (l : ℕ∞) (hl : 0 < l) :
    ∃ t : std p k σ w l ×ₛ jetPerf p k n E l ⟶ std p k σ w l,
      Gr.Pavilion (trailHere ..) (trailHere ..) t := by
  refine ⟨{ app := fun x => reset hl x.1 x.2, naturality := fun _ _ => (reset_map ..).symm },trail_zar ..,?_⟩
  refine isPullback_of_app rfl ?_ ?_
  · rintro A ⟨x,g⟩ ⟨y,h⟩ e (m : x = y)
    subst y
    exact Prod.ext rfl (reset_inj hl _ e)
  · intro A y x e
    obtain ⟨g,rfl⟩ := reset_surj hl e.symm
    exact ⟨(x,g),rfl,rfl⟩

variable [ChartedAPI k] [AmpleAPI] [Grass.API] [Gr.PavilionLocal k]

private lemma greenhouse {l u : ℕ} (hl : 0 < l)
    (hu : Room w l u) (pos : 0 < (u : ℕ∞)) :
    PerfectQP (std p k σ w l) ∧ ∃ L : ELine (actStd p k σ w hu pos).gd, Ample L.val := by
  have off : IsAffine (pt k) := ⟨_,⟨(ptIso k).symm⟩⟩
  obtain ⟨qp,L,M,a,e⟩ := chain.bloom (trailHere p k σ w l) w (pb.isPullback ..)
    ⟨PerfectQP.pt p,.one _,.one _,off.ample _,rfl⟩
    (vine p k σ hu pos (by exact_mod_cast hl))
  have := qp.qcSepScheme
  obtain ⟨_,h⟩ := pavilion p k σ w l (by exact_mod_cast hl)
  have amp := a.pull_affine (h.affine ((jet.isAffine ..).perfection p))
  exact ⟨h.perfectQP qp ((jet.stadium p k n E l).qp.perfection p) amp,M,e ▸ amp⟩

variable (n E)

public lemma twistPQ : TwistPQAPI p k n E where
  law σ w _ _ hl hu pos := by
    obtain ⟨qp,a⟩ := greenhouse p k σ w hl hu pos
    exact ⟨qp, fun h b => h.perfectQP b qp a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
