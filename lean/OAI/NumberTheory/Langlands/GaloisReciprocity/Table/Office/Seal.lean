module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Office

/-!
# Complements pull back through travels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ArithmeticIntersections Fwd.Delivery
open scoped Ac
variable {A : Arith} [A.Full] {P : PrimePlaces A} {t : Terrain} {L : ℝ} {T : ETape P L}

namespace Office

open Combinatorics.Langlands

section
variable {C : Ac} [Abel C] {M N : C}

lemma complements {Z : Type*} [Lattice Z] [BoundedOrder Z] [IsModularLattice Z]
    {x y u v : Z} (hs : x ⊔ y = ⊤) (hd : u ⊓ v = ⊥) (hx : x ≤ u) (hy : y ≤ v) :
    u = x := by
  have e : y ⊓ u = ⊥ := le_bot_iff.mp ((le_inf inf_le_right
    (inf_le_left.trans hy)).trans hd.le)
  simpa [hs, e] using sup_inf_assoc_of_le y hx

lemma pull_comp {f : Mor M N} (mono : f.Monic)
    {x y : Sb M} {u v : Sb N} (c : IsCompl x y) (d : IsCompl u v)
    (hx : f.push x ≤ u) (hy : f.push y ≤ v) : f.pull u = x := by
  refine complements c.sup_eq_top ?_ (Mor.push_le_iff.mp hx) (Mor.push_le_iff.mp hy)
  rw [← f.pull_inf,d.inf_eq_bot,Mor.pull_bot,mono.ker]

lemma push_comp {f : Mor M N} (epi : f.Epic)
    {x y : Sb M} {u v : Sb N} (c : IsCompl x y) (d : IsCompl u v)
    (hx : f.push x ≤ u) (hy : f.push y ≤ v) : f.push x = u := by
  refine (complements ?_ d.inf_eq_bot hx hy).symm
  rw [← f.push_sup,c.sup_eq_top,Mor.push_top,epi.range]

lemma reflect {f : Mor M N} (mono : f.Monic) {x y : Sb M} (e : f.push x ≤ f.push y) :
    x ≤ y := (Mor.push_le_iff.mp e).trans (mono.pull_push y).le

lemma cmp {f : Mor M N} (mono : f.Monic) {x y : Sb M}
    (hi : f.push x ⊓ f.push y = ⊥) (hu : f.push x ⊔ f.push y = f.range) :
    IsCompl x y :=
  ⟨disjoint_iff.mpr (mono.push_injective (by rw [mono.push_inf, hi, Mor.push_bot])),
   codisjoint_iff.mpr (mono.push_injective (by rw [Mor.push_sup, hu, Mor.push_top]))⟩

end

variable (h : Office T) {x y : Letter t T}
include h

lemma dry (c : x.Dry y) (i : Page t L) :
    IsCompl (x.glyph i.box i.w) (y.glyph i.box i.w) := by
  apply cmp (h.mono i)
  · rw [x.push,y.push, ← RankUnit.val_inf, (c i).inf_eq_bot]
    rfl
  · rw [x.push,y.push, ← RankUnit.val_sup, (c i).sup_eq_top]
    rfl

lemma wet (c : x.Wet y) (i : Page t L) (p : t.good) (j) {a b} (hab : a < b) :
    IsCompl (x.ink p j i.box i.w a b) (y.ink p j i.box i.w a b) := by
  apply cmp (h.wet_mono i p a b)
  · rw [x.wet_push h,y.wet_push h,Letter.localCut,Letter.localCut,
      dite_eq_left hab,dite_eq_left hab,← RankUnit.val_inf, (c ..).inf_eq_bot]
    rfl
  · rw [x.wet_push h,y.wet_push h,Letter.localCut,Letter.localCut,
      dite_eq_left hab,dite_eq_left hab,← RankUnit.val_sup, (c ..).sup_eq_top,h.wet_range]
    rfl

lemma stable (c : x.Dry y) (u : x.Travels) (v : y.Travels) : x.glyph.Stable .broad := by
  intro p B w z hw hz le
  have f {x : Letter t T} (u : x.Travels) :
      (T.radSG p B w z).push (x.glyph B z) ≤ x.glyph B w := by
    apply reflect (h.v.evG_monic hw)
    rw [← Mor.seq_push, ← h.v.ev_radTG p B (B.val.mass_pos.trans hw).le le, Mor.seq_push,
      x.push ⟨B,w,hw⟩, x.push ⟨B,z,hz⟩]
    exact u.rad p hw hz le
  exact push_comp (h.v.radSG_iso p B le).epic (h.dry c ⟨_,_,hz⟩)
    (h.dry c ⟨_,_,hw⟩) (f u) (f v)

omit [A.Full] h in
lemma mass_split {B C D : t.Frame L} (e : SplitFrame B C D) :
    B.val.mass = C.val.mass + D.val.mass := by
  simp only [Box.mass, e.cage, e.dage, FBand.len, e.lo, e.mid, e.hi]
  ring

lemma pure (c : x.Dry y) (u : x.Travels) (v : y.Travels) {ρ} (s : x.Size ρ) :
    x.glyph.Pure .broad where
  stable := h.stable c u v
  restrict {B C w} hb hc le := by
    have f {x : Letter t T} (u : x.Travels) :
        (T.resG B C w).push (x.glyph C w) ≤ x.glyph B w := by
      apply reflect (h.v.evG_monic hb)
      rw [← Mor.seq_push, h.v.res_evG le (B.val.mass_pos.trans hb).le,
        x.push ⟨B,w,hb⟩, x.push ⟨C,w,hc⟩]
      exact u.larger hb hc le
    exact pull_comp (h.v.resG_monic le w) (h.dry c ⟨_,_,hc⟩)
      (h.dry c ⟨_,_,hb⟩) (f u) (f v)
  split {B C D w} e hb := by
    change B.val.mass < w at hb
    have k := mass_split e
    have hc : C.val.mass < w := by linarith [D.val.mass_pos]
    have hd : D.val.mass < w := by linarith [C.val.mass_pos]
    rw [h.glyph_size s ⟨B,w,hb⟩, h.glyph_size s ⟨C,w,hc⟩, h.glyph_size s ⟨D,w,hd⟩]
    exact (congrArg (ρ * ·) k).trans (mul_add ..)

lemma wet_away (c : x.Wet y) (u : x.Currents) (v : y.Currents)
    (p : t.good) (j) {q B r w a b} (e : q ≠ p.val) (hr : Zone.broad.allows B r)
    (hw : Zone.broad.allows B w) (le : r ≤ w) :
    (T.radSR p q B r w a b).push (x.ink p j B w a b) = x.ink p j B r a b := by
  rcases le_or_gt b a with z|z
  · exact h.win_eq z (T.S ..) _ _
  have f {x : Letter t T} (u : x.Currents) :
      (T.radSR p q B r w a b).push (x.ink p j B w a b) ≤ x.ink p j B r a b := by
    apply reflect (h.v.evR_monic p hr a b)
    rw [← Mor.seq_push, ← h.v.ev_radTR p q B (B.val.mass_pos.trans hr).le le, Mor.seq_push,
      x.wet_push h ⟨B,r,hr⟩ p, x.wet_push h ⟨B,w,hw⟩ p,
      Letter.localCut,Letter.localCut,dite_eq_left z,dite_eq_left z]
    exact u.away ⟨p,a,b,z⟩ j hr hw e le
  exact push_comp (h.v.radSR_iso e B le a b).epic (h.wet c ⟨_,_,hw⟩ p j z)
    (h.wet c ⟨_,_,hr⟩ p j z) (f u) (f v)

lemma wet_pull (c : x.Wet y) (u : x.Currents) (v : y.Currents)
    {B C w} (hb : Zone.broad.allows B w) (hc : Zone.broad.allows C w)
    (p : t.good) (j k : ℤ) {a b}
    (f : Mor (P.reduce p a b (T.S C w).obj) (P.reduce p a b (T.S B w).obj))
    (e : f ≫ₐ T.evR p B w a b = T.evR p C w a b)
    (le : ∀ {x : Letter t T}, x.Currents → ∀ z,
      (x.l ⟨C,w,hc⟩ ⟨p,a,b,z⟩ j).val ≤ (x.l ⟨B,w,hb⟩ ⟨p,a,b,z⟩ k).val) :
    f.pull (x.ink p k B w a b) = x.ink p j C w a b := by
  rcases le_or_gt b a with z|z
  · exact h.win_eq z (T.S ..) _ _
  have mono : f.Monic := Mor.Monic.of_seq (e.symm ▸ h.v.evR_monic p hc a b)
  have g {x : Letter t T} (u : x.Currents) :
      f.push (x.ink p j C w a b) ≤ x.ink p k B w a b := by
    apply reflect (h.v.evR_monic p hb a b)
    rw [← Mor.seq_push,e,x.wet_push h ⟨B,w,hb⟩ p, x.wet_push h ⟨C,w,hc⟩ p,
      Letter.localCut,Letter.localCut,dite_eq_left z,dite_eq_left z]
    exact le u z
  exact pull_comp mono (h.wet c ⟨_,_,hc⟩ p j z) (h.wet c ⟨_,_,hb⟩ p k z) (g u) (g v)

end Office

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
