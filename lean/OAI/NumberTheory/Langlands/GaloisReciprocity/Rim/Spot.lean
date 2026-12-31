module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rim.Reel
import OAI.NumberTheory.Langlands.Score.ScoreAffine

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Rim
open Filter _root_.MeasureTheory Set
open scoped Topology

/-!
# Finding cheap cuts in a sum

A marker may be used at a fixed scale together with a background.
Given a proxy (squeezed resolution and a fee bound) for the marker,
approximate a specified level of the result by a cheap cut.
Only need fixed laws of marker and result. Takes care of tails
without requiring the background to be bounded; uses submodularity
at finite lattice combinations.
-/

variable {S : Static} {A : Alphabet} {U : Screen S} {f : Fee U}
  {x y : U.Flag A} {B D r κ T t : ℝ}

private theorem vanishes (μ : Measure ℝ) [IsFiniteMeasure μ]
    {g : ℝ → Set ℝ} (hm : ∀ p, MeasurableSet (g p)) (ha : Antitone g)
    (he : ∀ x, ∃ p, x ∉ g p) :
    Tendsto (fun R => μ.real (g R)) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (hm i).nullMeasurableSet) ha ⟨0, measure_ne_top _ _⟩
  rw [show ⋂ i, g i = ∅ from eq_empty_of_forall_notMem (by simpa using he), measure_empty] at h
  simpa only [ENNReal.toReal_zero] using! (ENNReal.tendsto_toReal (by simp)).comp h

private theorem pick_resolution (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (hr : 0 < r) (t : ℝ) :
    ∃ κ > 0, ∃ R > 2 * κ, μ.real (Iio (-R)) + μ.real (Ici (R - 2*κ)) +
      ν.real (Ico (t - 5*(κ*r)) t) ≤ ε := by
  have l : Tendsto (fun R => μ.real (Iio (-R))) atTop (𝓝 0) :=
    vanishes μ (fun _ => measurableSet_Iio)
      (fun _ _ h => Iio_subset_Iio (neg_le_neg h)) (fun x => ⟨-x, by simp⟩)
  have m : Tendsto (fun R => μ.real (Ici R)) atTop (𝓝 0) :=
    vanishes μ (fun _ => measurableSet_Ici)
      (fun _ _ h => Ici_subset_Ici.mpr h) (fun x => ⟨x+1, by simp⟩)
  have n : Tendsto (fun R => ν.real (Ico (t - Real.exp (-R)) t)) atTop (𝓝 0) := by
    apply vanishes ν (fun _ => measurableSet_Ico)
    · intro a b hab
      apply Ico_subset_Ico (by gcongr) le_rfl
    · intro x
      rcases lt_or_ge x t with h|h
      · refine ⟨-Real.log ((t-x)/2), ?_⟩
        rw [neg_neg, Real.exp_log (by linarith)]
        rintro ⟨h', -⟩
        linarith
      · exact ⟨0,fun h' => h'.2.not_ge h⟩
  obtain ⟨R, hR, h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (((l.add m).add n).eventually (gt_mem_nhds (by simpa using hε : 0+0+0 < ε)))).exists
  let κ := Real.exp (-R) / (5 * r)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨κ, hk, R + 2*κ, by linarith, ?_⟩
  rw [add_sub_cancel_right, show 5 * (κ * r) = Real.exp (-R) by unfold κ; field_simp]
  exact (add_le_add (add_le_add (measureReal_mono (Iio_subset_Iio (by linarith))) le_rfl)
    le_rfl).trans h.le

private theorem fin_cost {ι : Type} (s : Finset ι) (v : ι → U.Cut A)
    (h : ∀ i, f.bill (v i) ≤ ↑B) :
    f.bill (s.sup v) ≤ ↑(s.card * B : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_comm _ 1, add_mul, one_mul, EReal.coe_add]
    exact (le_add_of_nonneg_right (f.bill_nonneg _)).trans
      ((f.bill_submod _ _).trans (add_le_add (h i) ih))

private theorem rect_le (x y : U.Flag A) (hr : 0 < r)
    (u v : ℝ) (h : t < u*r + v) :
    x.ge u ⊓ y.ge v ≤ (x.scale r + y).ge t := by
  apply le_trans _ ((x.scale r + y).gt_le_ge t)
  rw [Score2.toScore_add, Score2.toScore_scale, Score.gt_add]
  exact le_iSup₂_of_le (u*r,v) h (by simp [Score.ge_scale _ hr, hr.ne'])

private theorem Proxy.at (hp : Proxy f x κ T B) (hk : 0 < κ)
    (g : ℝ) (h₁ : -T ≤ g - 2*κ) (h₂ : g - κ ≤ T) :
    ∃ u, x.ge g ≤ u ∧ u ≤ x.ge (g - 2*κ) ∧ f.bill u ≤ ↑(B/κ : ℝ) := by
  convert hp.sample h₁ (by linarith) h₂ using 1
  rw [sub_add_cancel, show g - κ - (g - 2*κ) = κ by ring]

private theorem rank_add (u v a b c : U.Cut A) (hab : a ⊓ b ≤ c)
    (hu : u ≤ (c ⊔ a) ⊔ v) :
    rk u ≤ rk c + (rk (⊤ : U.Cut A) - rk b) + rk v := by
  linarith only [rk_mono hu, rk_mono hab, rk_sup_add_rk_inf a b,
    rk_mono (le_top (a := a ⊔ b)), rk_mono (le_inf hab inf_le_left),
    rk_sup_add_rk_inf c a, rk_sup_add_rk_inf (c ⊔ a) v, rk_nonneg ((c ⊔ a) ⊓ v)]

/-- For fixed laws of the marker and of the sum, uniformly find a cheap cut
near a desired level. No atom conditions. -/
theorem spot (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hr : 0 < r) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∃ T > 0, ∃ C > 0,
      ∀ {S : Static} {A : Alphabet} {U : Screen S} (f : Fee U)
        (x y : U.Flag A) (B D : ℝ), 0 ≤ B → 0 ≤ D →
        x.law = μ → (x.scale r + y).law = ν →
        Proxy f x κ T B → (∀ s, f.bill (y.ge s) ≤ ↑D) →
        ∃ v : U.Cut A, rdist ((x.scale r + y).ge t) v ≤ ε ∧ f.bill v ≤ ↑(C * (B + D) : ℝ) := by
  obtain ⟨κ,hk,R,hR,h⟩ := pick_resolution μ ν hε hr t
  let J := Icc (-R) R
  let g := fun j : J => j.val - κ/2
  obtain ⟨G,hG⟩ := isCompact_Icc.elim_finite_subcover
    (fun j : J => Ioo (g j) (g j + κ)) (fun _ => isOpen_Ioo)
    (s := J) (fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩, by simp [g]; constructor <;> linarith⟩)
  have gc (j : J) : -(R+3*κ) ≤ g j - 2*κ := by unfold g; linarith [j.prop.1]
  have gd (j : J) : g j - κ ≤ R+3*κ := by unfold g; linarith [j.prop.2]
  refine ⟨κ,hk,R+3*κ, by linarith, (G.card+1 : ℝ)*(1+1/κ), by positivity, ?_⟩
  intro S A U f x y B D hB hD hx hz hp hy
  let z := x.scale r + y
  have hd : 0 < κ*r := mul_pos hk hr
  obtain ⟨hi,lhi,uhi,chi⟩ := hp.at hk R (by linarith) (by linarith)
  choose w lw uw cw using fun j => hp.at hk (g j) (gc j) (gd j)
  let v := G.sup fun j => w j ⊓ y.ge (t - κ*r - (g j + κ)*r)
  let lo := y.ge (t - κ*r + R*r)
  have hv : z.ge t ≤ (v ⊔ lo) ⊔ hi := by
    apply (z.ge_le_gt (by linarith : t - κ*r < t)).trans
    dsimp only [z]
    rw [Score2.toScore_add, Score2.toScore_scale, Score.gt_add]
    apply iSup₂_le
    rintro ⟨a,b⟩ (hab : _ < a+b)
    dsimp only
    rw [Score.ge_scale _ hr]
    rcases le_total R (a/r) with hg|hg
    · exact inf_le_left.trans (((x.ge_antitone hg).trans lhi).trans le_sup_right)
    rcases le_total (a/r) (-R) with hl|hl
    · have ht : t - κ*r + R*r ≤ b := by linarith [(div_le_iff₀ hr).mp hl]
      exact inf_le_right.trans ((y.ge_antitone ht).trans (le_sup_right.trans le_sup_left))
    obtain ⟨j,hj,hl',hu'⟩ := mem_iUnion₂.mp (hG ⟨hl, hg⟩)
    apply le_trans _ (le_sup_left.trans le_sup_left)
    refine Finset.le_sup_of_le hj (inf_le_inf ((x.ge_antitone hl'.le).trans (lw j))
      (y.ge_antitone ?_))
    linarith [(div_lt_iff₀ hr).mp hu']
  let c := t - 5*(κ*r)
  have uv : v ≤ z.ge c := by
    refine Finset.sup_le fun j _ => le_trans (inf_le_inf (uw j) le_rfl) ?_
    apply rect_le x y hr
    unfold c
    linarith
  have ulo : lo ⊓ x.ge (-R) ≤ z.ge c := by
    rw [inf_comm]
    apply rect_le x y hr
    unfold c
    linarith
  refine ⟨(v ⊔ lo) ⊔ hi,?_,?_⟩
  · rw [rdist_of_le hv]
    apply le_trans _ h
    rw [← hx, ← hz, ← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.mpr (by linarith))
      measurableSet_Ici, ← compl_Ici, measureReal_compl measurableSet_Ici]
    simp only [Score.law_real_Ici, Score.law_real_univ]
    linarith only [rk_mono uhi, rank_add _ hi lo _ _ ulo
      (sup_le_sup (sup_le_sup uv le_rfl) le_rfl)]
  · have sup (a b : U.Cut A) : f.bill (a ⊔ b) ≤ f.bill a + f.bill b :=
      (le_add_of_nonneg_right (f.bill_nonneg _)).trans (f.bill_submod a b)
    have cv : f.bill v ≤ ↑(G.card*(B/κ + D) : ℝ) := by
      refine fin_cost _ _ (fun j => ?_)
      rw [EReal.coe_add]
      exact (le_add_of_nonneg_left (f.bill_nonneg _)).trans
        ((f.bill_submod _ _).trans (add_le_add (cw j) (hy _)))
    refine ((sup _ _).trans (add_le_add ((sup _ _).trans (add_le_add cv (hy _))) chi)).trans ?_
    rw [← EReal.coe_add, ← EReal.coe_add]
    apply EReal.coe_le_coe_iff.mpr
    rw [mul_assoc (_ + 1)]
    have hs : B/κ + D ≤ (1+1/κ)*(B+D) := by
      simp only [div_eq_mul_inv]
      linarith only [hB,mul_nonneg hD (inv_nonneg.mpr hk.le)]
    apply le_trans _ (mul_le_mul_of_nonneg_left hs (by positivity))
    exact le_of_eq (by ring)

end Rim
end OAI.NumberTheory.Langlands.GaloisReciprocity
