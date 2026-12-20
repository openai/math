module

public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.PV.Forms
import OAI.NumberTheory.ShaAV.MX.RI.Words

/-! ## Parametrizing sections by (ordered) word coefficients -/

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable (X : AV) (L : ℕ)

abbrev Row (X : AV) (L : ℕ) := (Fin L → X.ι) → ℂ

lemma word_mem (d : Fin L → X.ι) : (∏ i, X.var (d i)) ∈ X.forms L := by
  classical
  have aux (s : Finset (Fin L)) : (∏ i ∈ s, X.var (d i)) ∈ X.forms s.card := by
    induction s using Finset.induction_on with
    | empty => simpa using X.one_mem
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi, Finset.prod_insert hi, add_comm]
      exact X.mul_mem (X.var_mem _) ih
  simpa using aux Finset.univ

/-- Evaluate a row of coefficients as a form. -/
def rowForm : Row X L →ₗ[ℂ] X.forms L where
  toFun a := ⟨∑ d, a d • (∏ i, X.var (d i)),
    (X.forms L).sum_mem fun d _ => (X.forms L).smul_mem _ (word_mem X L d)⟩
  map_add' a b := Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
  map_smul' c a := Subtype.ext (by simp [smul_smul, Finset.smul_sum])

lemma rowForm_apply (a : Row X L) (x : X) :
    (rowForm X L a).val x = ∑ d, a d * ∏ i, X.coord x (d i) := by
  simp [rowForm, Finset.prod_apply]
lemma rowForm_act {g : AutC} (hg : X.Stable g) (a : Row X L) (x : X) :
    (rowForm X L (g ∘ a)).val (X.act g x) = g ((rowForm X L a).val x) := by
  simp [rowForm_apply, hg.coord_act]

variable {X L}

lemma rowForm_cov {K : Amb} (h : X.Defined K) {a : Row X L}
    (ha : ∀ g, Fixes g K → g ∘ a = a) :
    Covariant X.act K (rowForm X L a).val := by
  intro g hg x
  simpa only [ha g hg] using rowForm_act X L (h hg) a x

lemma rowForm_word (X : AV) (L : ℕ) (x : X) :
    ∃ a, (rowForm X L a).val x ≠ 0 := by
  classical
  obtain ⟨i,hi,-⟩ := X.normalized x
  refine ⟨Pi.single (fun _ => i) 1, ?_⟩
  simp [rowForm_apply, Pi.single_apply, hi]

lemma rowForm_ev {w : World} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous L)
    (hc : ∀ d, w.v (f.coeff d) ≤ 1) :
    ∃ a, (∀ i, w.v (a i) ≤ 1) ∧ (rowForm X L a).val = X.ev f := by
  obtain ⟨a,ha,rfl⟩ := MX.exists_words (fun c => w.v c ≤ 1) (by simp) hf hc
  exact ⟨a, ha, by simp [rowForm, X.ev_X]⟩

lemma rowForm_fee [X.Standard] [X.Algebraic] [MetricKit] {w : World} [Mist.Ultra w.v]
    (hs : X.slack w = 1) {a : Row X L} (ha : ∀ i, w.v (a i) ≤ 1) (x : X) :
    X.fee 1 L w (rowForm X L a).val x ≤ 1 := by
  rw [AV.fee, rowForm_apply, AV.meter_one, X.weight_eq hs, inv_pow, ← div_eq_mul_inv]
  rw [div_le_one (pow_pos (X.size_pos w x) _)]
  simpa only [w.loss_ultra, one_mul] using
    w.v_sum Finset.univ (fun d => a d * ∏ i, X.coord x (d i))
      (pow_nonneg (X.size_pos w x).le L) (by
        intro d _
        rw [map_mul]
        apply (mul_le_of_le_one_left (w.v.nonneg _) (ha d)).trans
        rw [map_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => w.v.nonneg _)
          (fun i _ => X.le_size w x (d i))).trans (by simp))

end SAV.Mark
