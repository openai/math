module

public import OAI.NumberTheory.ShaAV.Analytic.Gauss

/-!
# Lipschitz estimates and translations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} {w : World} {r s : ι → ℝ} {x y : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}
open Filter Topology

private lemma loss_two_ge_one (w : World) : 1 ≤ w.loss 2 := by cases w <;> norm_num

private lemma loss_two_pos (w : World) : 0 < w.loss 2 :=
  zero_lt_one.trans_le (loss_two_ge_one w)

lemma add_disc_half (w : World) (hx : x ∈ w.disc (fun i => r i / w.loss 2))
    (hy : y ∈ w.disc (fun i => r i / w.loss 2)) : x + y ∈ w.disc r :=
  fun i => (w.v_add _ _).trans_lt ((lt_div_iff₀' (loss_two_pos w)).mp (max_lt (hx i) (hy i)))

lemma sub_disc_half (w : World) (hx : x ∈ w.disc (fun i => r i / w.loss 2))
    (hy : y ∈ w.disc (fun i => r i / w.loss 2)) : x - y ∈ w.disc r :=
  fun i => (w.v_sub _ _).trans_lt ((lt_div_iff₀' (loss_two_pos w)).mp (max_lt (hx i) (hy i)))

lemma add_disc_ultra (w : World) [Mist.Ultra w.v]
    (hx : x ∈ w.disc r) (hy : y ∈ w.disc r) : x + y ∈ w.disc r :=
  w.add_disc_half (by simpa [w.loss_ultra]) (by simpa [w.loss_ultra])

lemma sub_disc_ultra (w : World) [Mist.Ultra w.v]
    (hx : x ∈ w.disc r) (hy : y ∈ w.disc r) : x - y ∈ w.disc r :=
  w.sub_disc_half (by simpa [w.loss_ultra]) (by simpa [w.loss_ultra])

lemma exists_add_disc (w : World) (hs : ∀ i, s i < r i) :
    ∃ t : ι → ℝ, (∀ i, 0 < t i) ∧
      ∀ y ∈ w.cdisc s, ∀ z ∈ w.disc t, y + z ∈ w.disc r :=
  ⟨fun i => r i - s i, fun i => sub_pos.mpr (hs i),
    fun _ hy _ hz i => (w.v.add_le _ _).trans_lt <|
      (add_lt_add_of_le_of_lt (hy i) (hz i)).trans_eq (add_sub_cancel _ _)⟩

variable [Finite ι]

lemma exists_unif_add_disc (w : World) (hs : ∀ i, s i < r i) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ w.cdisc s, ∀ z ∈ w.disc (fun _ => a), y + z ∈ w.disc r := by
  obtain ⟨t, ht, hadd⟩ := w.exists_add_disc hs
  obtain ⟨a, ha, ha'⟩ := exists_pos_lt ht
  exact ⟨a, ha, fun y hy z hz => hadd y hy z fun i => (hz i).trans (ha' i)⟩

lemma disc_open (w : World) (hx : x ∈ w.disc r) :
    ∃ a : ℝ, 0 < a ∧ ∀ y ∈ w.disc (fun _ => a), x + y ∈ w.disc r := by
  obtain ⟨a, ha, hadd⟩ := w.exists_unif_add_disc hx
  exact ⟨a, ha, hadd x (fun _ => le_rfl)⟩

lemma Analytic.translate (hf : w.Analytic r f)
    (h : ∀ z ∈ w.disc s, y + z ∈ w.disc r) :
    w.Analytic s (fun z => f (y + z)) :=
  hf.comp (fun i => (w.analytic_const s (y i)).add (w.analytic_apply s i)) h

lemma Analytic.analyticAt (hf : w.Analytic r f) (hx : x ∈ w.disc r) :
    w.AnalyticAt f x := by
  obtain ⟨a, ha, h⟩ := w.disc_open hx
  exact ⟨a, ha, hf.translate h⟩

lemma Analytic.hasSeriesAt (hf : w.Analytic r f)
    (h : ∀ z ∈ w.disc s, y + z ∈ w.disc r) :
    w.HasSeries s (fun z => f (y + z)) (w.seriesAt f y) :=
  (hf.translate h).hasSeries

lemma Analytic.gaussAt (hf : w.Analytic r f) (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B)
    (h : ∀ z ∈ w.disc s, y + z ∈ w.disc r) :
    w.Gauss s (w.seriesAt f y) B :=
  (hf.hasSeriesAt h).gauss fun z hz => hb _ (h z hz)

lemma Gauss.seriesAt (hF : w.Gauss r F B)
    (h : ∀ z ∈ w.disc s, y + z ∈ w.disc r) :
    w.Gauss s (w.seriesAt (w.sum F) y) B :=
  hF.converges.analytic.gaussAt hF.bound h

variable {a : ℝ}

lemma Analytic.lipschitz_of_translate (hf : w.Analytic r f)
    (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B) (hx : x ∈ w.disc r) (hs : ∀ i, 0 < s i)
    (h : ∀ z ∈ w.disc s, y + z ∈ w.disc r)
    (ha : 0 ≤ a) (hxy : ∀ i, w.v (x i - y i) ≤ a * s i) :
    w.v (f x - f y) ≤ w.loss 2 * B * a := by
  have hy : y ∈ w.disc r := by simpa using h _ (w.zero_mem_disc hs)
  have hsub z (hz : z ∈ w.disc r) : w.v (f z - f y) ≤ w.loss 2 * B :=
    (w.v_sub _ _).trans
      (mul_le_mul_of_nonneg_left (max_le (hb z hz) (hb y hy)) (loss_two_pos w).le)
  rcases lt_or_ge a 1 with ha'|ha'
  · have hg := (hf.translate h).sub (w.analytic_const s (f y))
    have hz : x - y ∈ w.disc s :=
      fun i => (hxy i).trans_lt (mul_lt_of_lt_one_left (hs i) ha')
    rw [mul_comm _ a]
    simpa using hg.schwarz (by simp) (fun z hz => hsub _ (h z hz)) hz ha hxy
  · exact (hsub x hx).trans (le_mul_of_one_le_right
      ((w.v.nonneg _).trans (hsub x hx)) ha')

lemma Analytic.lipschitz (hf : w.Analytic r f) (hb : ∀ x ∈ w.disc r, w.v (f x) ≤ B)
    (hx : x ∈ w.disc r) (hy : y ∈ w.disc (fun i => r i / w.loss 2))
    (ha : 0 ≤ a) (hxy : ∀ i, w.v (x i - y i) ≤ a * r i) :
    w.v (f x - f y) ≤ w.loss 4 * B * a := by
  have h4 : w.loss 4 = w.loss 2 * w.loss 2 := by cases w <;> norm_num
  rw [show w.loss 4 * B * a = w.loss 2 * B * (w.loss 2 * a) by rw [h4]; ring]
  refine hf.lipschitz_of_translate hb hx (w.disc_pos hy)
    (fun _ hz => w.add_disc_half hy hz)
    (mul_nonneg (loss_two_pos w).le ha) fun i => ?_
  rw [mul_comm _ a, mul_assoc, mul_div_cancel₀ _ (loss_two_pos w).ne']
  exact hxy i

/-- Lipschitz estimate on an inner disc (on the whole disc in the
ultrametric case). -/
lemma Gauss.lipschitz (hF : w.Gauss r F B)
    (hx : x ∈ w.disc r) (hy : y ∈ w.disc (fun i => r i / w.loss 2))
    (ha : 0 ≤ a) (hxy : ∀ i, w.v (x i - y i) ≤ a * r i) :
    w.v (w.sum F x - w.sum F y) ≤ w.loss 4 * B * a :=
  hF.converges.analytic.lipschitz hF.bound hx hy ha hxy

lemma Analytic.exists_lipschitz (hf : w.Analytic r f) (hs : ∀ i, s i < r i) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ w.cdisc s, ∀ y ∈ w.cdisc s, ∀ a : ℝ, 0 ≤ a →
      (∀ i, w.v (x i - y i) ≤ a) → w.v (f x - f y) ≤ C * a := by
  choose t hst htr using fun i => _root_.exists_between (hs i)
  obtain ⟨B, hb⟩ := hf.bounded htr
  obtain ⟨d, hd, hadd⟩ := w.exists_unif_add_disc hst
  let C := w.loss 2 * B / d
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x hx y hy a ha hxy =>
    le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C _) ha)⟩
  rw [show C * a = w.loss 2 * B * (a / d) by unfold C; ring]
  refine (hf.restrict (fun i => (htr i).le)).lipschitz_of_translate
    (fun z hz => hb z (w.disc_subset_cdisc hz)) (w.cdisc_subset_disc hst hx)
    (fun _ => hd) (hadd y hy) (div_nonneg ha hd.le) fun i => ?_
  rw [div_mul_cancel₀ _ hd.ne']
  exact hxy i

lemma AnalyticAt.continuous (hf : w.AnalyticAt f x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y, (∀ i, w.v (y i - x i) ≤ δ) → w.v (f y - f x) < ε := by
  obtain ⟨b, hb, hf⟩ := hf
  obtain ⟨C, hC, hl⟩ := hf.exists_lipschitz fun _ => half_lt_self hb
  obtain ⟨δ, hd, hd'⟩ := _root_.exists_between (lt_min (half_pos hb) (div_pos he hC))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd'
  refine ⟨δ, hd, fun y hy => ?_⟩
  apply lt_of_le_of_lt _ ((lt_div_iff₀' hC).mp h₂)
  simpa using hl (y - x) (fun i => (hy i).trans h₁.le) 0
    (w.zero_mem_cdisc fun _ => (half_pos hb).le) δ hd.le (by simpa)

lemma AnalyticAt.continuous_add (hf : w.AnalyticAt f x) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ w.disc (fun _ => δ), w.v (f (x + y) - f x) < ε := by
  obtain ⟨δ, hd, hd'⟩ := hf.continuous he
  exact ⟨δ, hd, fun y hy => hd' _ fun i => by simpa using (hy i).le⟩

lemma AnalyticAt.limit (hf : w.AnalyticAt f x)
    {α : Type*} {l : Filter α} {u : α → ι → ℂ}
    (hu : ∀ i, w.Limit l (fun a => u a i) (x i)) :
    w.Limit l (fun a => f (u a)) (f x) := by
  rw [limit_iff_lt]
  intro ε he
  obtain ⟨δ, hd, hd'⟩ := hf.continuous he
  exact (eventually_all.mpr (fun i => limit_iff.mp (hu i) δ hd)).mono fun _ => hd' _

end OAI.NumberTheory.RankCircuits.EC.World
