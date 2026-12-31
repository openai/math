module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Family.SkyMax
public import Mathlib.MeasureTheory.Measure.Prod
import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyBranch
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Pairwise independence after optimization and normalization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

namespace Family

open Score MeasureTheory

variable {A : ℕ → Stage} {X : Obj A} (P : Family X)

/-- Full independence in the pair law. -/
def Independent : Prop :=
  ∀ i j t s, rk ((P.left i j).ge t ⊓ (P.right i j).ge s) =
    rk ((P.left i j).ge t) * rk ((P.right i j).ge s)

variable {P}

private theorem Best.rigid (h : P.Best) (z : X.Lat) (hc : P.Clean z) (n : ℕ) (t : ℝ) :
    rk (diagCut z n ⊓ (P.flag n).ge t) = rk z * rk ((P.flag n).ge t) := by
  by_cases hb : rk z ≤ rk (⊥ : X.Lat)
  · obtain rfl := eq_of_le_of_rk_ge bot_le hb; simp [diagCut]
  by_cases ht : rk (⊤ : X.Lat) ≤ rk z
  · obtain rfl := eq_of_le_of_rk_ge le_top ht; simp [diagCut]
  push Not at hb ht
  let p : ℝ≥0 := ⟨rk z,rk_nonneg _⟩
  let q : ℝ≥0 := ⟨_,(sub_pos.mpr ht).le⟩
  have pe : (p : ℝ) = rk z := rfl
  have qe : (q : ℝ) = rk (⊤ : X.Lat) - rk z := rfl
  obtain ⟨Y,Q,hQ⟩ := P.branch bot_le hb (.inl rfl) P.clean_bot hc p (by simp [pe])
  obtain ⟨Z,R,hR⟩ := P.branch le_top ht (.inr rfl) hc P.clean_top q rfl
  have first (m) : (P.flag m).cutLaw (diagCut z m) = p • (Q.flag m).law := by
    rw [hQ]; simp [diagCut]
  have mix (m) : (P.flag m).law = p • (Q.flag m).law + q • (R.flag m).law := by
    rw [← first, ← hR]
    simp [diagCut]
  have rig := Beacon.rigid (fun n => (Q.flag n).law) (fun n => (R.flag n).law)
    (fun n => (P.flag n).law) (p := p) (by simpa [pe] using hb) (q := q)
    (sub_pos.mpr ht) (by simp [pe, qe]) mix (Q.mem _) (R.mem _)
    (by simpa only [pay_eq] using h Y Q) (by simpa only [pay_eq] using h Z R)
  rw [inf_comm, ← cutLaw_real_Ici, first, ← congrFun rig n]
  simp [pe]

theorem Best.independent (h : P.Best) : P.Independent := by
  intro i j t s
  have best : (P.fresh i).Best := by
    intro _ Q
    refine (h _ Q).trans ?_
    simp [pay_eq]
  have rigid := best.rigid _ (P.zero_fresh i t) j s
  rw [← P.rk_fresh, rigid]
  simp only [← law_real_Ici, law_fresh, left, right, law_up]


theorem Independent.scale (h : P.Independent) {s : ℝ} (hs : 0 < s) :
    (P.scale hs.le).Independent := by
  intro i j a b
  simp only [left, right, flag_scale, up_scale, ge_scale _ hs]
  exact h i j _ _

theorem Independent.pair (h : P.Independent) (i j) :
    (P.left i j).pairLaw (P.right i j) = (P.flag i).law.prod (P.flag j).law := by
  refine measure_ext_Ici_prod fun s t => ?_
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  simp only [← measureReal_def, pairLaw_real_Ici_prod_Ici, h i j s t]
  simp only [← law_real_Ici, left, right, law_up]

theorem independent (h : Starts A) :
    ∃ X : Obj A, ∃ P : Family X, P.Independent ∧ P.var 1 = 1 := by
  obtain ⟨X,P,b,v⟩ := maximize h
  have hs : 0 < (Real.sqrt (P.var 1))⁻¹ := by positivity
  refine ⟨X,P.scale hs.le, b.independent.scale hs, ?_⟩
  rw [var_scale, inv_pow, Real.sq_sqrt v.le, inv_mul_cancel₀ v.ne']

end Family

end OAI.NumberTheory.Langlands.Separation.FlagSky
