module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Stove
public import OAI.NumberTheory.Langlands.BoxBook
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Boiling, in canvas coordinates

Left (each terminal): stencil contains a full tail and is contained
in input + one output column. Right (center): stencil meets input
in a thermal prefix and lies under input + a thermal output prefix.
These simple emitter order relations give the metric inequalities for
the heat step. On the right we need also the smoothing scale large
enough for the one particular distance appearing in `Hard`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Nozzle

open Langlands
open Langlands.PageMatrix Loom Langlands.EN

section

variable (C : Canvas) {R : Type} [Ring R]

/-- Input and output zones; stencil projector written as input zone
plus input-output paste. -/
def stencilProj (P : Matrix C.Tags C.Tags R) : Matrix C.I C.I R :=
  zone C.auxIn + paste C.auxTag C.auxIn P

def tailProj (T : (Matrix C.Tags C.Tags R)ˣ) : Matrix C.I C.I R :=
  box C.auxIn ((↑(T⁻¹):Matrix C.Tags C.Tags R) * zone (R := R) (Fin.succEmb C.m) * (T : Matrix C.Tags C.Tags R))

lemma apart : Apart C.auxIn C.auxTag := by simp [Apart]

lemma stencil_eq (P : Matrix C.Tags C.Tags R) : stencilProj C P =
    (inc (R := R) C.auxIn + inc (R := R) C.auxTag * P) * prj (R := R) C.auxIn := by rw [Matrix.add_mul]; rfl

lemma stencil_split (P : Matrix C.Tags C.Tags R) :
    prj (R := R) C.auxIn * (inc (R := R) C.auxIn + inc (R := R) C.auxTag * P) = 1 := by
  rw [Matrix.mul_add,prj_inc,(apart C).prj_inc_assoc,add_zero]

lemma stencil_idem (P : Matrix C.Tags C.Tags R) :
    IsIdempotentElem (stencilProj C P) := by
  rw [stencil_eq]
  exact idem_of_split (stencil_split C P)

lemma tail_split (T : (Matrix C.Tags C.Tags R)ˣ) :
    (prj (R := R) (Fin.succEmb C.m) * (T : Matrix C.Tags C.Tags R)) *
      ((↑(T⁻¹) : Matrix C.Tags C.Tags R) * inc (R := R) (Fin.succEmb C.m)) = 1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (T : Matrix C.Tags C.Tags R), T.mul_inv,
    Matrix.one_mul,prj_inc]

lemma tail_eq (T : (Matrix C.Tags C.Tags R)ˣ) :
    tailProj C T =
    box C.auxIn (((↑(T⁻¹) : Matrix C.Tags C.Tags R) * inc (R := R) (Fin.succEmb C.m)) *
      (prj (R := R) (Fin.succEmb C.m) * (T : Matrix C.Tags C.Tags R))) := by
  simp only [tailProj, zone, Matrix.mul_assoc]

lemma tail_sub (T : (Matrix C.Tags C.Tags R)ˣ) : SubIdem (tailProj C T) (zone (R := R) C.auxIn) := by
  rw [tail_eq]
  exact box_sub _ (idem_of_split (tail_split C T))

end

variable {C : Canvas} {X : Type} [MetricSpace X] [Zero X] (s : Loom C X)

section

variable (hn : s.book.Normalized)
include hn

private lemma stencil_info (P : s.Stripe) :
    s.book.rk (stencilProj C P) = count C ∧ s.book.pos (stencilProj C P) = s.stencil P := by
  rw [stencil_eq,s.book.rk_split hn C.auxIn (stencil_split C P),
      ← s.book.cpos_split (stencil_split C P)]
  exact ⟨by simp [count,Canvas.Tags],rfl⟩

private lemma box_info {M : Type} [Fintype M] [DecidableEq M]
    (a : C.Tags ↪ C.I) (m : M ↪ C.Tags)
    {c : Matrix C.Tags M s.R} {r : Matrix M C.Tags s.R} (h : r*c = 1) :
    s.book.rk (box a (c*r)) = Fintype.card M ∧
    s.book.pos (box a (c*r)) = s.book.cpos (inc a * c) := by
  have h' : (r * prj (R := s.R) a) * (inc (R := s.R) a * c) = 1 := by rw [Matrix.mul_assoc,prj_inc_assoc,h]
  rw [box_eq,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc]
  exact ⟨s.book.rk_split hn (m.trans a) h', (s.book.cpos_split h').symm⟩

private lemma zone_size (a : C.Tags ↪ C.I) : s.book.rk (zone a) = count C := by
  rw [s.book.rk_zone hn]; simp [count,Canvas.Tags]

end

variable [CAT0Cone X] {v : X} {K : LabelKit} {G : Geo K} [EmCore G] {A : ALab K}
  (S : Stove s.book v A G)
  {D : ℝ}

lemma left (hn : s.book.Normalized) (hD : 0 ≤ D)
    (P : s.Stripe) (T : s.Stripeˣ) (c : Matrix C.Tags Unit s.R)
    (r : Matrix Unit C.Tags s.R) (hc : r*c = 1)
    (low : S.pole (tailProj C T) 1 ≤ S.pole (stencilProj C P) 1)
    (high : S.pole (stencilProj C P) 1 ≤ S.pole (zone C.auxIn + box C.auxTag (c*r)) 1) :
    s.BoilsLeft D v P T c := by
  obtain ⟨mg,pg⟩ := stencil_info s hn P
  obtain ⟨mq,pq⟩ := box_info s hn C.auxIn (Fin.succEmb _) (tail_split C T)
  rw [← tail_eq] at mq pq
  obtain ⟨mj,pj⟩ := box_info s hn C.auxTag (cell 0) hc
  have h := ((apart C).orth.symm.of_sub (box_sub _ (idem_of_split hc))).symm
  have k := S.boils h (tail_sub C T) zero_le_one le_rfl zero_le_one le_rfl (.inl rfl)
    (zone_size s hn _) (by rw [mj]; simp) (by rw [mq]; simp [count])
    _ (stencil_idem C P) mg low (high.trans le_sup_right) hD
  rw [pg,pq,pj,← s.book.cpos_inc,one_dilate,one_dilate] at k
  exact k

lemma right [BTMetric (Em G A)] (hn : s.book.Normalized) (hD : 0 ≤ D)
    (P : s.Stripe)
    (meet : S.pole (stencilProj C P) 1 ⊓ S.pole (zone C.auxIn) D =
      S.pole (zone C.auxIn) (1-(count C)⁻¹))
    (high : S.pole (stencilProj C P) 1 ≤
      S.pole (zone C.auxIn) 1 ⊔ S.pole (zone C.auxTag) ((count C)⁻¹))
    (approx : dist (S.pole (stencilProj C P) 1) (S.pole (zone C.auxIn) D)^2 ≤
      dist (S.smooth (S.pole (stencilProj C P) 1)) (S.smooth (S.pole (zone C.auxIn) D))^2 + 1) :
    s.BoilsRight D v P := by
  have l : 1 ≤ count C := by simp [count]
  have lp := zero_lt_one.trans_le l
  have d := inv_nonneg.mpr lp.le
  have d' := inv_le_one_of_one_le₀ l
  have k := sub_nonneg.mpr d'
  have ki : (1-(count C)⁻¹) * count C = count C - 1 := by
    rw [sub_mul,one_mul,inv_mul_cancel₀ lp.ne']
  let i : Matrix C.I C.I s.R := zone C.auxIn
  have h : OrthIdem i (zone C.auxTag) := (apart C).orth
  obtain ⟨mg,pg⟩ := stencil_info s hn P
  unfold Loom.BoilsRight Loom.plus
  rw [s.book.cpos_inc,s.book.cpos_inc,← pg]
  constructor
  · refine S.boils h (.refl h.left) d d' k (sub_le_self _ d) (.inr rfl) (zone_size s hn _)
      ?_ ?_ _ (stencil_idem C P) mg (le_of_eq_of_le meet.symm inf_le_left) ?_ hD
    · rw [zone_size s hn, inv_mul_cancel₀ lp.ne']
    · rw [show s.book.rk i = count C from zone_size s hn _,ki]
    · apply high.trans
      exact sup_le_sup (S.mono (.refl h.left) zero_le_one (le_add_of_nonneg_right k))
        (S.mono (by rw [add_comm i]; exact h.symm.subLeft) d le_rfl)
  · unfold Loom.Hard
    rw [S.ray (stencil_idem C P) zero_le_one,one_dilate,S.ray (zone_idem _) hD] at approx
    refine sub_le_iff_le_add.mpr (le_trans ?_ approx)
    have e : dist (S.smooth (S.pole i (1-(count C)⁻¹))) (S.smooth (S.pole i D)) ≤
        dist (S.pole (stencilProj C P) 1) (S.pole i D) := by
      refine (S.contract ..).trans ?_
      simpa only [i, meet,inf_idem] using BTMetric.dist_inf_right_le
        (S.pole (stencilProj C P) 1) (S.pole (zone C.auxIn) D) (S.pole (zone C.auxIn) D)
    refine le_trans ?_ (pow_le_pow_left₀ dist_nonneg e 2)
    rw [S.ray h.left k,S.ray h.left hD,dist_coneAdd_flow _ _ k hD,
      mul_pow,sq_abs,s.book.pos_norm h.left.vreg, show s.book.rk i = count C from zone_size s hn _]
    linear_combination 2*D * ki +
      (mul_nonneg (sq_nonneg (1-(count C)⁻¹)) lp.le)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Nozzle
