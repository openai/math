module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free

/-!
# Free cuts and monotonicity

Helpers towards Lumen:
* a cut with passive-covered cylinder is free, since the cylinder is fixed
  under moves;
* action against a fixed cut is monotone with respect to image containment
  whenever the covers commute;
* this lets us compute rectangles between wrapped cuts via passive covers.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.LumenAux

open scoped Ac
open Free (covered wr_range square)

variable {B : Bench} {p : Lamp B} {X Y Z E P Q : B.N}
variable {l : p.Lit} (h : p.eye.Rich) (w : p.eye.Power)

include h

private theorem by_tests {f : Mor (p.eval X) (p.eval Z)} {g : Mor (p.eval Y) (p.eval Z)}
    (test : ∀ a : Mor (p.eval Z) (p.eval Z), g ≫ₐ a = 0 → f ≫ₐ a = 0) :
    f.range ≤ g.range := by
  obtain ⟨b,e⟩ := h.rows g.range g.range.proj
  rw [Sb.ker_proj] at e
  rw [← e,Mor.range_le_ker_iff]
  apply test
  rw [← Mor.range_le_ker_iff,e]

private theorem move_le (m) {f : Mor (p.eval X) (p.eval Z)} {g : Mor (p.eval Y) (p.eval Z)}
    (e : f.range ≤ g.range) :
    (p.eye.store.move m f).range ≤ (p.eye.store.move m g).range := by
  obtain ⟨r,hr,hf⟩ := p.eye.store.exists_tiny f
  obtain ⟨s,hs,hg⟩ := p.eye.store.exists_tiny g
  obtain ⟨k,j,-,ji,km,-⟩ := B.S.extend m (hr.sup hs)
  rw [← hf (km.mono le_sup_left), ← hg (km.mono le_sup_right)]
  apply by_tests h
  intro a ha
  have t : g ≫ₐ p.eye.store.move j a = 0 := by
    rw [← p.eye.store.move_one g, ← ji,p.eye.store.move_mul,
      ← p.eye.store.move_seq,ha,p.eye.store.move_zero]
  apply p.eye.store.move_injective j
  dsimp only
  rw [p.eye.store.move_zero, p.eye.store.move_seq, ← p.eye.store.move_mul,
    ji,p.eye.store.move_one, ← Mor.range_le_ker_iff]
  exact e.trans (Mor.range_le_ker_iff.mpr t)

include w

theorem wrapped_free {A : p.Cut X} (ha : l.palet.Wrapped A) : p.Free A := by
  intro r br
  obtain ⟨m,hm⟩ := br
  obtain ⟨f,hf⟩ := covered h A
  obtain ⟨E,P,e,g,hg⟩ := ha
  have he : 0 < l.palet.rank E := by rw [e]; exact zero_lt_one
  refine ⟨B.s.move m f,?_, (B.s.supports_move m f).mono hm⟩
  change (p.eval.map g).push ⊤ = p.wr A E at hg
  rw [Mor.push_top] at hg
  have hc := hg
  rw [← hf, wr_range h w] at hc
  have hi := le_antisymm (move_le h m hc.le) (move_le h m hc.ge)
  rw [p.eye.store.move_passive, p.eye.store.move_wr, ← p.eye.map_move, ← wr_range h w, hg] at hi
  exact le_antisymm ((l.palet.wr_le he).mp hi.ge) ((l.palet.wr_le he).mp hi.le)

theorem passive_mono (l : p.Lit) {a : Mor P Z} {b : Mor Q Z}
    (e : l.palet.map a ⊤ ≤ l.palet.map b ⊤) (A : l.palet.Cut X) :
    l.palet.map (X ◁ₐ a) (l.palet.wr A P) ≤
      l.palet.map (X ◁ₐ b) (l.palet.wr A Q) := by
  obtain ⟨f,rfl⟩ := covered h A
  change (p.eval.map a).push ⊤ ≤ (p.eval.map b).push ⊤ at e
  rw [Mor.push_top, Mor.push_top] at e
  change (p.eval.map _).push (p.wr _ P) ≤ (p.eval.map _).push (p.wr _ Q)
  rw [← p.eye.active.wl_passive, ← p.eye.active.wl_passive,
    square h w _ _ (.passive_right ..), square h w _ _ (.passive_right ..)]
  exact Mor.push_mono _ (Mor.push_mono _ (l.palet.wr_mono e))

theorem rectangle_cover {A : p.Cut X} {D : p.Cut Y} (f : Mor P (Y ⊗ₒ E))
    (ha : l.palet.Wrapped A)
    (hf : l.palet.map f ⊤ = l.palet.wr D E) :
    l.palet.map (tAssoc X Y E).hom (l.palet.wr (p.rectangle A D) E) =
      l.palet.map (X ◁ₐ f) (l.palet.wr A P) := by
  have hfree := wrapped_free h w ha
  change (p.eval.map f).push ⊤ = p.wr D E at hf
  rw [Mor.push_top] at hf
  change (p.eval.map _).push (p.wr _ E) = (p.eval.map _).push (p.wr _ P)
  rw [Free.rectangle_assoc h w hfree, ← hf, Free.rectangle_range h w hfree,
    p.eye.active.wl_passive]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.LumenAux
