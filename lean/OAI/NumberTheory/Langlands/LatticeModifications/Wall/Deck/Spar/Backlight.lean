module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Quiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Footprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Saturation of tubes by one step in a spar -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar
open AG Space Sampling _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {F : FieldOver R.toGround} {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)}

def backlight (P : Y.Spar) (Z : Set (Y.space F.ring)) : Set (Y.space F.ring) :=
  {x | ∃ w, P.src.app w = x ∧ P.tgt.app w ∈ Z}

lemma clings_backlight [UltraCharted R.k] (P : Y.Spar) (hx : Charted Y.space)
    (hs : ClosedImm (s.inc ≫ Y.spIncl)) (h : Y.Clings Z s) :
    Y.Clings (P.backlight Z) s := by
  have h' : Tube (ptMap Y.spIncl '' s.set) Z := h
  have hc : IsClosed (ptMap Y.spIncl '' s.set) := by
    rw [← s.range, ← Set.range_comp, ← ptMap_comp']
    exact hs.pt.isClosed_range
  apply tube_of_crumb
  intro U T x ys rep hy
  choose w e m using hy
  obtain ⟨b,rb⟩ := (P.charted.repExact U F.ball_vClosed).realize w
  have bx := ((hx.repExact U F.ball_vClosed).eq_iff (rb.app P.src) rep).mpr (.of_forall e)
  have hb := h'.crumb_mem hc T (rb.app P.tgt) (.of_forall m)

  rw [← bx, ← P.src.naturality]
  rw [← P.tgt.naturality, ← footprint_range hs.defines] at hb
  obtain ⟨y,_,_,_,e,_⟩ := trace_source hs.defines _ (show _ from le_bot_iff.mp hb)
  rw [e, ← ptMap_point]
  exact ⟨_,(mem_red_iff _).mp y.property ⊥,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Spar
