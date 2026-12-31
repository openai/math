module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian
import OAI.NumberTheory.Langlands.UltraLimit.UltraTitsBridge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bell
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps

/-!
# Projecting films

A script projects to a Tits vector with squared speed the slot count.
Its film has normal law. Also transfer pair-law independence for
scripts using apart ports.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open ArithmeticGeometry.Langlands

open EN Noise Pitch Fwd ProbabilityTheory _root_.Filter
open scoped _root_.MeasureTheory Topology

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]

theorem Instrument.Ready.W_nontrivial {d : Instrument s υ} (h : d.Ready) :
    Nontrivial d.W := by
  refine ⟨Word.mk d.k 1, 0, ?_⟩
  rw [Ne, Word.mk_eq_zero]
  simp only [OneMemClass.coe_one, norm_one, not_le]
  have hp : 1 < ((resChar K).val : ℝ) := by exact_mod_cast (resChar K).prop.one_lt
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp h.positive.ne')

namespace Date.Valid

variable {d : Date s υ} (h : d.Valid)
include h

theorem has_pane : Nonempty d.pane := by
  by_contra! hempty
  simpa [h.rank] using h.sound.rank_eq


variable {A : Alphabet} (D F : d.pane → d.S.Flag A) {w : ℝ}

theorem law_draw {μ} (hμ : ∀ i, (D i).law = μ) : (d.T.draw D).law = μ := by
  obtain ⟨j⟩ := h.has_pane
  calc
    _ = (d.T.draw (fun _ ↦ D j)).law := by
      rw [h.sound.law_eq, h.sound.law_eq (d.T.draw (fun _ ↦ D j))]
      simp [h.sound.res_draw, hμ]
    _ = μ := by simp [h.sound.draw_const, h.rank, hμ]

theorem pairLaw_draw {μ} (hμ : ∀ i, (D i).pairLaw (F i) = μ) :
    (d.T.draw D).pairLaw (d.T.draw F) = μ := by
  obtain ⟨j⟩ := h.has_pane
  calc
    _ = (d.T.draw (fun _ ↦ D j)).pairLaw (d.T.draw (fun _ ↦ F j)) := by
      rw [h.sound.pairLaw_eq, h.sound.pairLaw_eq (d.T.draw (fun _ ↦ D j))]
      simp [h.sound.res_draw, hμ]
    _ = μ := by simp [h.sound.draw_const, h.rank, hμ]

theorem pairing_draw :
    pairing (d.T.draw D) (d.T.draw F) =
      ∑ j, d.T.wt j * (d.T.pane j).rank * pairing (D j) (F j) := by
  simp only [Score2.pairing_eq, h.sound.pair_draw, mul_assoc]

theorem pairing_draw_eq (hw : ∀ j, pairing (D j) (F j) = w) :
    pairing (d.T.draw D) (d.T.draw F) = w := by
  simp only [h.pairing_draw, hw, ← Finset.sum_mul, ← h.sound.rank_eq, h.rank, one_mul]

theorem pairing_draw_ge (hw : ∀ j, w ≤ pairing (D j) (F j)) :
    w ≤ pairing (d.T.draw D) (d.T.draw F) := by
  rw [h.pairing_draw]
  conv_lhs => rw [← one_mul w, ← h.rank, h.sound.rank_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw _)
    (mul_nonneg (h.sound.nonneg j) (d.T.pane j).rank_nonneg)

end Date.Valid

namespace Calendar.Script

variable {c : Calendar s υ I}
  {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]
  (p : c.Script ι m) (q : c.Script ι n) (b b' : Ori) {i : I}

theorem width_film (h : (c.d i).Valid) :
    dist (p.film b i) 0 = Real.sqrt (Fintype.card m) := by
  rw [← Real.sqrt_sq dist_nonneg, ← pairing_self]
  congr 1
  apply h.pairing_draw_eq
  intro j
  rw [score, Rack.pairing_run, h.ready.climate.pairing_tag, ← sq]
  have := h.ready.W_nontrivial
  exact pole_sq_mul_card_fun _ _ _

theorem law_film (h : (c.d i).Valid) :
    (p.film b i).law = gaussianReal 0 (Fintype.card m) := by
  have := h.ready.W_nontrivial
  apply h.law_draw
  intro j
  rw [score, Rack.law_run, h.ready.climate.law_tag]
  congr 1
  exact (congrArg Real.toNNReal (pole_sq_mul_card_fun _ _ _)).trans (by simp)

theorem pairLaw_film (h : (c.d i).Valid)
    (ha : ∀ j, (p.main b ⟨i,j⟩).Apart (q.main b' ⟨i,j⟩)) :
    (p.film b i).pairLaw (q.film b' i) =
      (gaussianReal 0 (Fintype.card m)).prod (gaussianReal 0 (Fintype.card n)) := by
  have := h.ready.W_nontrivial
  apply h.pairLaw_draw
  intro j
  rw [score, score, Rack.pairLaw_run, h.ready.climate.pairLaw_tag_of_apart (ha j)]
  congr 2 <;> exact (congrArg Real.toNNReal (pole_sq_mul_card_fun _ _ _)).trans (by simp)


variable [DecidableEq ι] (l : ι → ℕ)

/-- Projection of a script. -/
def project : Tits (c.Space l) :=
  UltraLimit.titsLim c.u 1 _ (fun i ↦ radialEnd (p.film b i))

variable [hc : Fact c.Valid]
include hc

theorem rep : c.Rep (p.film b) (p.project b l) := by
  apply UltraLimit.titsRep_lim
  apply UltraBound.of_tendsto (C := Real.sqrt (Fintype.card m))
  simp only [Pi.zero_apply, Pi.one_apply, NNReal.coe_one, radialEnd_speed, one_mul]
  exact tendsto_nhds_of_eventually_eq (hc.out.eventually.mono fun _ h ↦ p.width_film b h)

theorem rep_of {f : c.Film ι} (hf : ∀ᶠ i in c.u, p.film b i = f i) :
    c.Rep f (p.project b l) := by
  intro x z hx t
  exact (p.rep b l hx t).congr (hf.mono fun _ h ↦ by simp only [h])

theorem speed : dist (p.project b l) 0 ^ 2 = Fintype.card m := by
  have h := UltraLimit.TitsRep.speed (p.rep b l)
  simp only [Pi.one_apply, NNReal.coe_one, radialEnd_speed, one_mul] at h
  rw [tendsto_nhds_unique h (tendsto_nhds_of_eventually_eq
    (hc.out.eventually.mono fun _ g ↦ p.width_film b g))]
  exact Real.sq_sqrt (by positivity)

theorem pairing_ge {t : ℝ}
    (ht : ∀ w, w < t → ∀ᶠ a in c.all, w ≤ pairing (p.score b a) (q.score b' a)) :
    t ≤ pairing (p.project b l) (q.project b' l) := by
  let d := Real.sqrt (Fintype.card m) * Real.sqrt (Fintype.card n)
  let f (i : I) := pairing (p.film b i) (q.film b' i)
  have he : ∀ᶠ i in c.u, f i ∈ Set.Icc (-d) d := by
    filter_upwards [hc.out.eventually] with i hi
    apply abs_le.mp
    dsimp only [d]
    rw [← p.width_film b hi, ← q.width_film b' hi]
    exact abs_pairing_le ..
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (c.u.map f)
    (le_principal_iff.mpr he)
  change Tendsto f c.u (𝓝 x) at hx
  refine le_trans (b := x) ?_ ?_
  · by_contra! h
    obtain ⟨w, h₁, h₂⟩ := exists_between h
    apply h₁.not_ge
    apply ge_of_tendsto hx
    filter_upwards [hc.out.eventually, c.eventually_all.mp (ht w h₂)] with i hi hw
    exact hi.pairing_draw_ge _ _ hw
  · apply UltraLimit.TitsRep.pairing_ge (p.rep b l) (q.rep b' l)
    simpa only [Pi.one_apply, NNReal.coe_one, one_pow, one_mul, pairing_radialEnd]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Script
