module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Duel
import OAI.NumberTheory.Langlands.Active.ActiveMore
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Battery stability of wire comparisons

In a `Swivel`, with passive kernels, one can extend by arbitrary
passive batteries while maintaining Swivel comparison of kernels.
Neither Latch nor battery exposure required for this.
See also `iff_openPair` for a criterion when the changes can be
exposed on a pair of batteries as passive arrows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel

open CategoryTheory.Langlands

open scoped Ac
set_option autoImplicit false

variable {S E : Ac.{0}} [Tensor S] [Abel E] {F : AF S E} (A : Active F)
  {X Y X' Y' : S}

private theorem wr_range_le (f : Mor (F X) (F Y)) (g : Mor (F X') (F Y))
    (hg : g.Monic) (h : f.range ≤ g.range) (B : S) :
    (A.wr f B).range ≤ (A.wr g B).range := by
  obtain ⟨i, hi⟩ := hg.exists_lift f h
  rw [← hi, A.wr_seq]
  exact Mor.range_seq_le ..

variable [Abel S]

private theorem wr_expand (ex : F.Exact) (e : IsoA (F X) (F Y))
    (u : Sb X) (v : Sb Y) (h : e.hom.push (F.sub u) = F.sub v)
    (B : S) :
    (A.wr e.hom B).push (F.sub ((tRight B).sub u)) = F.sub ((tRight B).sub v) := by
  change (A.wr e.hom B).push (F.sub (u.incl ▷ₐ B).range) = F.sub (v.incl ▷ₐ B).range
  rw [ex.sub_range, ex.sub_range, ← A.wr_passive, ← A.wr_passive, ← Mor.range_seq, ← A.wr_seq]
  apply le_antisymm
  · apply wr_range_le _ _ _ (ex.map_monic v.incl_monic)
    rw [Mor.range_seq]; exact h.le
  · apply wr_range_le _ _ _ ((ex.map_monic u.incl_monic).seq e.hom_monic)
    rw [Mor.range_seq]; exact h.ge

variable {A} {T : Store} {d : Stored T A} {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}
  {u : Sb (X ⊗ₒ Y)} {v : Sb (X' ⊗ₒ Y')}

theorem expandTail (h : Swivel d α β (F.sub u) (F.sub v)) (ex : F.Exact) (B : S) :
    Swivel d α (A.wrIso β B) (F.sub (padR B u)) (F.sub (padR B v)) where
  test m n hd := by
    unfold padR
    rw [A.wrIso_hom, d.move_wr, ← A.map_aid, ex.sub_push, ex.sub_push,
      ← Mor.seq_push, ← A.map_assoc, Mor.seq_push, A.map_aid]
    rw [show A.map (d.move m α.hom) (d.move n β.hom) =
      (A.mapIso (d.moveIso m α) (d.moveIso n β)).hom from rfl,
      wr_expand A ex _ u v (h.test m n hd)]

def headCut (u : Sb (X ⊗ₒ Y)) (B : S) : Sb ((X ⊗ₒ B) ⊗ₒ Y) :=
  (tBraid _ _).hom.push (padR B ((tBraid _ _).hom.push u))

private theorem exchange (h : Swivel d α β (F.sub u) (F.sub v)) (ex : F.Exact) :
    Swivel d β α (F.sub ((tBraid _ _).hom.push u)) (F.sub ((tBraid _ _).hom.push v)) := by
  rw [ex.sub_push, ex.sub_push]; exact h.swap

theorem expandHead (h : Swivel d α β (F.sub u) (F.sub v)) (ex : F.Exact) (B : S) :
    Swivel d (A.wrIso α B) β (F.sub (headCut u B)) (F.sub (headCut v B)) :=
  ((h.exchange ex).expandTail ex B).exchange ex

variable {B C : S}

omit [Abel E] in
private theorem add_slot (A : Active F) (q : IsoA (F (tUnit S)) (F C)) (X Y : S) :
    (A.addIso q (X ⊗ₒ Y)).hom ≫ₐ F.map (tAssoc X Y C).hom =
      A.wl X (A.addIso q Y).hom := by
  have h : (tRUnit (X ⊗ₒ Y)).inv ≫ₐ (tAssoc X Y (tUnit S)).hom = X ◁ₐ (tRUnit Y).inv := by
    apply (tRUnit (X ⊗ₒ Y)).hom_epic.cancel.mp
    rw [← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq,
      ← tAssoc_tRUnit, Mor.seq_assoc, ← wl_seq, IsoA.hom_inv]
    simp
  change (F.map _ ≫ₐ A.wl _ q.hom) ≫ₐ _ = A.wl X (F.map _ ≫ₐ A.wl _ q.hom)
  rw [Mor.seq_assoc, A.wl_assoc, ← Mor.seq_assoc, ← F.map_seq, h, A.wl_seq, A.wl_passive]

variable (d)

theorem addTail (ex : F.Exact) (q : IsoA (F (tUnit S)) (F C)) (u : Sb (X ⊗ₒ Y)) :
    Swivel d (.refl _) (A.addIso q Y) (F.sub u) (F.sub (padR C u)) where
  test m n _ := by
    have hm : d.move n (A.addIso q Y).hom = (A.addIso (d.moveIso n q) Y).hom := by
      change d.move n (F.map _ ≫ₐ A.wl _ q.hom) = _
      rw [d.move_seq, d.move_passive, d.move_wl]
      rfl
    rw [IsoA.refl_hom, d.move_aid, A.aid_map, hm, padR, ex.sub_push,
      pushed_battery A (d.moveIso n q) ex, ← Mor.seq_push, add_slot]

theorem addHead (ex : F.Exact) (p : IsoA (F (tUnit S)) (F B)) (u : Sb (X ⊗ₒ Y)) :
    Swivel d (A.addIso p X) (.refl _) (F.sub u) (F.sub (headCut u B)) := by
  have h := (addTail d ex p ((tBraid _ _).hom.push u)).exchange ex
  rw [← Mor.seq_push, tSymmetry, Mor.aid_push] at h
  exact h

theorem addPair (ex : F.Exact) (p : IsoA (F (tUnit S)) (F B))
    (q : IsoA (F (tUnit S)) (F C)) (u : Sb (X ⊗ₒ Y)) :
    Swivel d (A.addIso p X) (A.addIso q Y) (F.sub u) (F.sub (padR C (headCut u B))) := by
  simpa using (addHead d ex p u).trans (addTail d ex q _)

/-- Criterion by opening to passive maps. No disjoint-support hypothesis. -/
theorem iff_openPair (ex : F.Exact) (faith : F.Faithful)
    (p : IsoA (F (tUnit S)) (F B)) (q : IsoA (F (tUnit S)) (F C))
    (f : Mor (X ⊗ₒ B) (X' ⊗ₒ B)) (g : Mor (Y ⊗ₒ C) (Y' ⊗ₒ C))
    (hf : F.map f = A.openR p α.hom) (hg : F.map g = A.openR q β.hom) :
    Swivel d α β (F.sub u) (F.sub v) ↔
    (f ⊗ₐ g).push (padR C (headCut u B)) = padR C (headCut v B) := by
  constructor
  · intro h
    apply faith.sub_injective
    rw [ex.sub_push, ← A.map_passive, hf, hg]
    exact ((addPair d ex p q u).symm.trans (h.trans (addPair d ex p q v))).transport
  · intro h
    have hw : Swivel d
        ((A.addIso p X).symm.trans (α.trans (A.addIso p X')))
        ((A.addIso q Y).symm.trans (β.trans (A.addIso q Y')))
        (F.sub (padR C (headCut u B))) (F.sub (padR C (headCut v B))) := by
      constructor
      intro m n _
      change (A.map (d.move m (A.openR p α.hom)) (d.move n (A.openR q β.hom))).push _ = _
      rw [← hf, ← hg, d.move_passive, d.move_passive, A.map_passive, ← ex.sub_push, h]
    have cancel {a b c d : E} (s : IsoA a b) (t : IsoA a c) (r : IsoA c d) :
        (s.trans (s.symm.trans (t.trans r))).trans r.symm = t := by apply IsoA.ext; simp
    simpa only [cancel] using ((addPair d ex p q u).trans hw).trans (addPair d ex p q v).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
