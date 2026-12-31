module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.TileBasic
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Point
import OAI.NumberTheory.Langlands.LatticeModifications.Distance
import OAI.NumberTheory.Langlands.LatticeModifications.IncSpace
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect

/-!
# Tiles are closed in chain space

At the closing positions, comparing two lattices that are nearby by
path distance. Use the criterion for two nearby families.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open AG Space _root_.CategoryTheory

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
variable {n : ℕ} {E : Type} {w : List (Step n E)}

private lemma equal_cut (e : E) (i : ℕ) (j : ℤ) :
    ∃ T : Set (chain p k w).Pt, IsClosed T ∧
      ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : chain p k w A),
        x.v i e = shrinkBy j (x.src e) ↔ ∀ t, point x t ∈ T := by
  let f : chain p k w ⟶ lat p k n := ⟨fun x => x.v i e, fun _ _ => rfl⟩
  let g : chain p k w ⟶ lat p k n :=
    ⟨fun x => shrinkBy j (x.src e), fun φ x => ((lat.shrinkHom_map φ).shrink _ _).symm⟩
  have h : lat.Close f g := by
    intro A _ x
    exact (((x.within_v (fun _ _ _ => latSpace.Edge.near) i).apply e).commens).symm.trans
      (Commens.shrink_self j _).symm
  obtain ⟨T,c,t⟩ := h.closed_le
  obtain ⟨U,d,u⟩ := h.symm.closed_le
  exact ⟨_,c.inter d, fun x => le_antisymm_iff.trans <|
    (and_congr (t x) (u x)).trans forall_and.symm⟩

public lemma tileChainIncidence [Finite E] (a : Mosaic w) : ClosedImm (a.tileChain p k) := by
  choose T c t using equal_cut p k (w := w)
  let cut := ⋂ e, ⋂ v, ⋂ (_ : a.Boundary e v), T e v.val (exponent w e v)
  have hc : IsClosed cut :=
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => c ..
  refine Subsp.perfect_closedImm (a.tiles p k) p (fun _ x hx => hits_local x hx) hc ?_
  intro A _ x
  simp only [cut,Set.mem_iInter]
  exact ⟨fun h p e v b => (t _ _ _ x).mp (h e v b) p,
    fun h e v b => (t _ _ _ x).mpr fun p => h p e v b⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
