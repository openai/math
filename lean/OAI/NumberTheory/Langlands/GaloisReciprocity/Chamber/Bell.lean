module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Debit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Swing
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.CAT0Basic

/-! Heat-cool cycle in a pressure pulse. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {S : Static} {Y A B : Alphabet} (T : Thermal S)
variable (X : Screen S) (p : Port Y A)

def toll (x : X.Flag A) :=
  debit x (X.play (T.tag p 1)) (X.play (T.tag p (-1)))

def chime (t : ℝ) (x : X.Flag A) :=
  x + X.play (T.tag p t) + X.play (T.tag p (-t))

lemma chime_cycle {t : ℝ} (ht : 0 ≤ t) (x : X.Flag A) :
    chime T X p t x = cycle x (X.play (T.tag p 1)) (X.play (T.tag p (-1))) t := by
  simp [cycle, ← Screen.play_scale, T.scale_tag _ _ ht, chime]

variable (t : ℝ)

lemma chime_dist (ht : 0 ≤ t) (x y : X.Flag A) :
    dist (chime T X p t x) (chime T X p t y) ≤ dist x y := by
  rw [chime_cycle _ _ _ ht, chime_cycle _ _ _ ht]
  exact cycle_dist ..

lemma toll_chime (ht : 0 ≤ t) (x : X.Flag A) :
    2*t*toll T X p (chime T X p t x) ≤ dist x 0 ^ 2 := by
  rw [toll, chime_cycle _ _ _ ht]
  apply cycle_energy _ _ _ _ ht
  rw [← Screen.play_add, T.add_tag, add_neg_cancel, T.tag_zero, Screen.play_zero]

lemma chime_fix {v} (h : Backdrop p v) : chime T X p t (X.play v) = X.play v := by
  rw [chime, ← Screen.play_add, ← Screen.play_add, h.restore]

variable [AddCommGroup B] (r : Y → B) (w : S.Flag B)

lemma bend_chime (hw : w + T.heat B t + T.heat B (-t) = w) (ht : 0 ≤ t) (x : X.Flag A) :
    bend X p r w (chime T X p t x) ≤ bend X p r w x := by
  let q := p.prod (.refl B)
  have add : chime T X q t (X.adjoin x w) = X.adjoin (chime T X p t x) w := by
    simp only [chime, q, T.tag_prod, T.tag_refl, Screen.play_adjoin, ← Screen.adjoin_add, hw]
  have comm (y) :
      X.run (pluck p r).port (chime T X q t y) =
        chime T X q t (X.run (pluck p r).port y) := by
    simp only [chime, q, Rack.run_add, ← Screen.play_run, pluck_tag]
  rw [bend, ← add, comm]
  exact chime_dist _ _ _ _ ht _ _

lemma bend_mid {x y : X.Flag A} {e : ℝ}
    (hx : bend X p r w x ≤ e) (hy : bend X p r w y ≤ e) :
    bend X p r w (interp x y (1/2)) ≤ e := by
  have ad : X.adjoin (interp x y (1/2)) w =
      interp (X.adjoin x w) (X.adjoin y w) (1/2) := by
    rw [Score2.interp_eq _ _ mh0 mh1, Score2.interp_eq _ _ mh0 mh1,
      ← Screen.adjoin_scale, ← Screen.adjoin_scale, ← Screen.adjoin_add,
      ← Score2.interp_eq w w mh0 mh1, interp_self]
  have cm (x y) : X.run (pluck p r).port (interp x y (1/2)) =
      interp (X.run (pluck p r).port x) (X.run (pluck p r).port y) (1/2) := by
    simp only [Score2.interp_eq _ _ mh0 mh1, Rack.run_add, Rack.run_scale]
  rw [bend, ad, cm]
  refine (dist_interp_interp_le _ _ _ _ mh0 mh1).trans ?_
  unfold bend at hx hy
  linarith

lemma toll_seed (t : ℝ) : toll T X p (X.play (T.tag p t)) = 0 := by
  rw [toll, debit, X.pair_play, X.pair_play, T.pair_tag_self, T.pair_tag_self]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
