module

public import OAI.NumberTheory.Langlands.OrientKnot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Blur
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Auxiliary amplification after a blur

Unblurring amounts, at each generator, to taking out a passive grading
piece from the auxiliary. Thus a cut amplified with the auxiliary moves
to an ordinary market cut (scaled with the remaining auxiliary). This
calculation needs no split premise or price smallness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT
open scoped Ac

variable {B : Bench} {p : Lamp B}
variable {X Y E : B.N}

lemma amplify_rekey (g : p.Bright) (u : p.Cut X) (i : IsoA Y E) :
    (p.eval.map (X ◁ₐ i.hom)).push (p.wr u Y) = p.wr u E := by
  refine le_antisymm (g.wr_natural ..) ?_
  have hi : (X ◁ₐ i.inv) ≫ₐ (X ◁ₐ i.hom) = aid _ := by
    rw [← wl_seq]
    simp
  have s := (p.eval.map (X ◁ₐ i.hom)).push_mono (g.wr_natural u i.inv)
  rwa [← Mor.seq_push, ← AF.map_seq, hi, AF.map_aid, Mor.aid_push] at s

lemma amplify_push (g : p.Bright) (u : p.Cut X) (f : Mor X Y) (Z : B.N) :
    p.wr ((p.eval.map f).push u) Z = (p.eval.map (f ▷ₐ Z)).push (p.wr u Z) :=
  (g.wr_push u _ Z).trans (by rw [Active.wr_passive])

variable (R : Graded B.N Grade)

private lemma dilate (g : p.Bright) (E : B.N) {a b c : Grade} (e : a + b = c)
    (u : p.Cut (R.v a)) :
    (p.eval.map (R.join E e)).push
      ((p.eval.map (tBraid ..).hom).push (p.wr u (E ⊗ₒ R.v b))) =
    (p.eval.map (tBraid ..).hom).push
      (p.wr ((p.eval.map (R.mul e)).push (p.wr u (R.v b))) E) := by
  rw [amplify_push g, ← amplify_rekey g u (tBraid (R.v b) E), ← g.wr_assoc]
  simp only [← Mor.seq_push, ← AF.map_seq]
  congr 2
  unfold Graded.join
  rw [R.braid e ((add_comm ..).trans e)]
  strings

/-- The passive refocus map sends the amplified cut to the corresponding
amplified *mixed* cut. -/
lemma swing_refocus (g : p.Bright) (x : Atom B.N Grade) (S : Finset ℕ)
    {a b c : Grade} (e : a + b = c) (ha : a = (x.blur R S).g) (hc : c = x.g)
    (u : p.Cut (R.v a)) :
    (p.eval.map (R.join x.aux (add_sub_cancel (x.g.onSlots S) x.g))).push
      ((p.eval.map (R.swing _ ha)).push (p.wr u (x.blur R S).aux)) =
    (p.eval.map (R.swing _ hc)).push
      (p.wr ((p.eval.map (R.mul e)).push (p.wr u (R.v b))) x.aux) := by
  subst a c
  have he : b = x.g - x.g.onSlots S := eq_sub_of_add_eq' e
  subst b
  rw [R.swing_rfl, R.swing_rfl]
  exact dilate R g _ e _

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
