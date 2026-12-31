module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.ConsoleBuild
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.WordCoh

/-! # Stability and rectangular compatibility; closing the console API -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
open scoped Ac
open Screen

variable {k V : Type} [CommRing k] {P : Pool V} {C : Ac.{0}} [Tensor C]
variable {L : V → C} {sm : k → (X : C) → Mor X X}
variable (D : Console P L sm) {u v : P.Word}

private theorem reorder {e : IsoA (u.objAt L) (v.objAt L)} (h : Reorder u v e) (x) :
    D.put v (e.inv ≫ₐ x ≫ₐ e.hom) = D.put u x := by
  obtain ⟨p,hp,rfl⟩ := h.slots
  exact D.coh p hp x

private theorem reorder_extend {w : P.Word} {d}
    {e : IsoA ((u.pair w d).objAt L) (v.objAt L)} (h : Reorder (u.pair w d) v e) :
    D.screen.Implements u v (w.objAt L) e :=
  fun x => (reorder D h _).trans ((D.pair u w d x (aid _)).trans (by rw [D.aid, mul_one]))

private theorem extends_word (h : u.rows ⊆ v.rows) :
    ∃ (w : P.Word) (d : Disjoint u.rows w.rows) (e : IsoA ((u.pair w d).objAt L) (v.objAt L)),
      Reorder (u.pair w d) v e ∧ D.screen.StableImplements u v (w.objAt L) e := by
  classical
  obtain ⟨w,hw⟩ := P.exists_word (v.rows \ u.rows)
  have d : Disjoint u.rows w.rows := by rw [hw]; exact Finset.disjoint_sdiff
  have eq : (u.pair w d).rows = v.rows := by
    rw [Pool.Word.rows_pair, hw, Finset.union_sdiff_of_subset h]
  obtain ⟨e,he⟩ := Reorder.exists_of_rows_eq L eq
  refine ⟨_,_,_,he,reorder_extend D he, fun t a b => ?_⟩
  have d' : Disjoint (t.pair u a).rows w.rows := by
    rw [Pool.Word.rows_pair, Finset.disjoint_union_left]
    exact ⟨b.mono_right (hw.symm ▸ Finset.sdiff_subset), d⟩
  exact reorder_extend D ((Reorder.assoc t u w a d' d (by rwa [eq])).trans
    (.pair _ b (.refl t) he))

section Tensor

variable {Y S T : C} (e : IsoA (S ⊗ₒ Y) T)

private def extLeft (X : C) : IsoA ((X ⊗ₒ S) ⊗ₒ Y) (X ⊗ₒ T) :=
  (tAssoc _ _ _).trans ((IsoA.refl _).tensor e)

private def extend {X X' : C} (f : Mor (X ⊗ₒ S) (X' ⊗ₒ S)) :
    Mor (X ⊗ₒ T) (X' ⊗ₒ T) :=
  (extLeft e _).inv ≫ₐ f ▷ₐ Y ≫ₐ (extLeft e _).hom

private theorem extend_seq {X X' X'' : C} (f : Mor (X ⊗ₒ S) (X' ⊗ₒ S))
    (g : Mor (X' ⊗ₒ S) (X'' ⊗ₒ S)) :
    extend e (f ≫ₐ g) = extend e f ≫ₐ extend e g := by
  simp [extend, wr_seq]

private theorem extend_wr {X X' : C} (i : Mor X X') :
    extend e (i ▷ₐ S) = i ▷ₐ T := by
  apply (extLeft e X).hom_isIso.cancel_left.mp
  rw [extend, IsoA.hom_inv_seq]
  change _ ≫ₐ (tAssoc _ _ _).hom ≫ₐ X' ◁ₐ e.hom =
    ((tAssoc _ _ _).hom ≫ₐ X ◁ₐ e.hom) ≫ₐ _
  rw [← Mor.seq_assoc, tAssoc_nat, tMap_aid, Mor.seq_assoc, wr_seq_wl,
    Mor.seq_assoc, wl_seq_wr]

end Tensor

section Rect

variable {D} (i : Mor (v.objAt L) (u.objAt L)) (p : Mor (u.objAt L) (v.objAt L))

private def Step (x y : D.model.R) (w : P.Word) : Prop :=
  ∃ a b f, D.put (u.pair w a) f = x ∧
    D.put (v.pair w b) (i ▷ₐ (w.objAt L) ≫ₐ f ≫ₐ p ▷ₐ (w.objAt L)) = y

variable {i p} {x y z : D.model.R} {w w' t : P.Word}

private theorem step_mono (h : Step (D := D) i p x y w) (sub : w.rows ⊆ t.rows)
    (c : Disjoint u.rows t.rows) (d : Disjoint v.rows t.rows) :
    Step (D := D) i p x y t := by
  obtain ⟨a,b,f,rfl,rfl⟩ := h
  obtain ⟨s,_,e,-,-,he⟩ := extends_word D sub
  refine ⟨c,d,extend e f,he u a c f,?_⟩
  rw [← extend_wr e i, ← extend_wr e p, ← extend_seq, ← extend_seq]
  exact he v b d _

private theorem unique (faith : D.Faithful) (h : Step (D := D) i p x y w)
    (h' : Step (D := D) i p x z w') : y = z := by
  classical
  obtain ⟨t,ht⟩ := P.exists_word (w.rows ∪ w'.rows)
  have hd : Disjoint u.rows t.rows ∧ Disjoint v.rows t.rows := by
    obtain ⟨a,b,-⟩ := h
    obtain ⟨a',b',-⟩ := h'
    simp [ht,a,b,a',b']
  obtain ⟨_,_,f,hf,rfl⟩ := step_mono h (ht.symm ▸ Finset.subset_union_left) hd.1 hd.2
  obtain ⟨_,_,g,hg,rfl⟩ := step_mono h' (ht.symm ▸ Finset.subset_union_right) hd.1 hd.2
  have : f = g := faith _ (hf.trans hg.symm)
  subst g
  rfl

end Rect

/-- The console construction and stability theorem. -/
public theorem haveConsole : HaveConsole where
  faithful P _ _ v := Console.faithful_chosen _ _ _ (v.exists_console P)
  stable D h :=
    { inj := h
      mem := D.mem
      exists_put := fun u => D.exists_put u
      aid := D.aid
      add := D.add
      seq := D.seq
      pair := D.pair
      move := D.move
      reorder := reorder D
      implements := extends_word D
      rect := by
        classical
        intro u v i p
        refine ⟨fun x => if h : ∃ y w, Step (D := D) i p x y w then h.choose else 0,
          fun w a b f => ?_⟩
        have ex : ∃ y t, Step (D := D) i p (D.screen.put (u.pair w a) f) y t :=
          ⟨_,w,a,b,f,rfl,rfl⟩
        dsimp only
        rw [dite_eq_left ex]
        obtain ⟨_,ht⟩ := ex.choose_spec
        exact unique (w' := w) h ht ⟨a,b,f,rfl,rfl⟩ }

