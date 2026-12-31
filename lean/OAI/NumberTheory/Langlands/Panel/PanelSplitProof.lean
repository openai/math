module

public import OAI.NumberTheory.Langlands.Panel.PanelSplit
import OAI.NumberTheory.Langlands.Panel.PanelSteps
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.Probability.Langlands.GaussianFourth
import OAI.NumberTheory.Langlands.Panel.PanelBookProof

/-! Finite band approximation: proof. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Panel

open Probability.Langlands

open MeasureTheory ProbabilityTheory Set

section Mesh

def trim (K t : ℝ) : ℝ := min (max t (-K)) K

variable {n : ℕ}

theorem round_exists {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∃ (n : ℕ) (c : Fin (n+1) → ℝ) (idx : ℝ → Fin (n+1)), StrictAnti c ∧
      Antitone idx ∧
      (∀ x (j : Fin n), idx x ≤ j.castSucc ↔ c j.castSucc ≤ x) ∧
      (∀ x, |trim K x - c (idx x)| ≤ δ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K/δ)
  let d := 2*K/n
  have hn' : 0 < (n:ℝ) := (by positivity : 0 < 2*K/δ).trans hn
  have hd : 0 < d := div_pos (by positivity) hn'
  have hd' : d < δ := (div_lt_comm₀ hn' hδ).mpr hn
  let c : Fin (n+1) → ℝ := fun i => K - d*i.val
  have hc : StrictAnti c := by
    intro i j h
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (by exact_mod_cast h) hd) _
  have clo : c (Fin.last _) = -K := by
    change K - (2*K/n)*n = -K
    rw [div_mul_cancel₀ _ hn'.ne']
    ring
  have chi : c 0 = K := by simp [c]
  have aux (x : ℝ) : ∃ i, IsLeast {j | c j ≤ trim K x} i :=
    Set.exists_min_image {j | c j ≤ trim K x} id (toFinite _) ⟨Fin.last _, show c _ ≤ trim K x by
      rw [clo]; exact le_min (le_max_right ..) (by linarith)⟩
  choose idx hidx using aux
  refine ⟨n, c, idx, hc, ?_, ?_, ?_⟩
  · intro x y h
    exact (hidx y).2 (le_trans (show c _ ≤ _ from (hidx x).1)
      (min_le_min (max_le_max h le_rfl) le_rfl))
  · intro x j
    have hl : -K < c j.castSucc := by rw [← clo]; exact hc (Fin.castSucc_lt_last _)
    have hu : c j.castSucc ≤ K := by rw [← chi]; exact hc.antitone (Fin.zero_le _)
    constructor
    · intro he
      have : c j.castSucc ≤ max x (-K) :=
        ((hc.antitone he).trans (hidx x).1).trans (min_le_left ..)
      exact (le_max_iff.mp this).resolve_right hl.not_ge
    · exact fun h => (hidx x).2 (le_min (h.trans (le_max_left ..)) hu)
  · intro x
    rw [abs_of_nonneg (sub_nonneg.mpr (show c _ ≤ _ from (hidx x).1))]
    generalize he : idx x = i
    induction i using Fin.cases with
    | zero =>
      rw [chi]
      exact (sub_nonpos.mpr (min_le_right ..)).trans hδ.le
    | succ i =>
      have hi : trim K x < c i.castSucc := by
        by_contra! h
        have le := (hidx x).2 h
        rw [he] at le
        exact Fin.castSucc_lt_succ.not_ge le
      have heq : c i.succ = c i.castSucc - d := by
        simp [c]
        ring
      linarith

end Mesh

section Clip

def clip {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score2 L) (K) := (F ⊔ Score2.constant (-K)) ⊓ Score2.constant K

theorem realizes_clip {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F : Score2 L) (K) : F.grid.Realizes (clip F K).toScore (trim K) :=
  (F.realizes.sup (F.grid.realizes_constant _)).inf (F.grid.realizes_constant _)

theorem trim_sq {K : ℝ} (hK : 0 < K) (x) :
    (x - trim K x)^2 ≤ x^4 / K^2 := by
  apply (le_div_iff₀ (by positivity : 0 < K^2)).mpr
  unfold trim
  rcases le_total x (-K) with h|h
  · rw [max_eq_right h, min_eq_left (by linarith), ← mul_pow, show x^4 = (x^2)^2 by ring]
    apply sq_le_sq' <;> nlinarith [sq_nonneg (x-K), sq_nonneg (x+K)]
  rw [max_eq_left h]
  rcases le_total K x with hx|hx
  · rw [min_eq_right hx, ← mul_pow, show x^4 = (x^2)^2 by ring]
    apply sq_le_sq' <;> nlinarith [sq_nonneg (x-K), sq_nonneg (x+K)]
  rw [min_eq_left hx, sub_self, zero_pow (by decide), zero_mul]
  positivity

theorem trim_int {B K : ℝ} (hK : 0 < K) {v} (hv : (v : NNReal) ≤ B.toNNReal)
    (hB : 0 ≤ B) :
    (∫ x : ℝ, (x - trim K x)^2 ∂gaussianReal 0 v) ≤ (2*B/K)^2 := by
  have hi : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 v) := by
    have hm : MemLp id (↑(4:ℕ) : ENNReal) (gaussianReal 0 v) := by
      simpa using memLp_id_gaussianReal 4
    simpa [(by decide : Even (4:ℕ)).pow_abs] using hm.integrable_norm_pow (by decide)
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
    (hi.div_const (K^2)) (Filter.Eventually.of_forall (trim_sq hK))) ?_
  rw [integral_div, integral_pow_four_gaussianReal, div_pow, mul_pow]
  have hv' : (v:ℝ) ≤ B := by
    simpa [hB] using NNReal.coe_le_coe.mpr hv
  gcongr
  norm_num

end Clip

variable {Ω ι : Type} [Fintype ι] {C D : Ac.{0}}
variable [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
attribute [local instance] bookAPI
variable (P : Panel Ω C D) (X : C) (p : Page Ω ι) (x : ι → ℝ)
variable {B K : ℝ}

theorem clip_bound (hB : 0 ≤ B) (h : P.rate * p.dot x x ≤ B)
    (hK : 0 < K) :
    dist (P.book X (p.point x)) (clip (P.book X (p.point x)) K) ≤
      Real.sqrt (len C X) * (2*B/K) := by
  rw [Score2.dist_eq, (P.book X (p.point x)).realizes.d2 (realizes_clip _ _),
    Score.law_grid, law_book, integral_smul_measure,
    ENNReal.toReal_ofReal (Length.nonneg ..), smul_eq_mul, Real.sqrt_mul (Length.nonneg ..)]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, trim_int hK (Real.toNNReal_le_toNNReal h) hB⟩

theorem score_exist
    {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} {c : Fin (n+1) → ℝ} (hc : Antitone c)
    {idx : ℝ → Fin (n+1)} (hi : Antitone idx)
    (th : ∀ x (j : Fin n), idx x ≤ j.castSucc ↔ c j.castSucc ≤ x)
    (err : ∀ x, |trim K x - c (idx x)| ≤ δ) :
    ∃ v : Score2 (Sb (P.J X)),
      (∀ t, v.ge t = (P.bandsSplit p x c hc X).part {i | t ≤ c i}) ∧
      dist (clip (P.book X (p.point x)) K) v ≤ Real.sqrt (len C X) * δ := by
  let F := P.book X (p.point x)
  let G := F.grid
  have hm : Monotone (fun y => c (idx y)) := fun _ _ h => hc (hi h)
  let v := G.score _ hm.measurable hm
  have hr : G.Realizes v (fun y => c (idx y)) := G.realizes_score ..
  have hb : v.Bounded := ⟨c (Fin.last _), c 0, (hr.inRange_iff ..).mpr
    (Filter.Eventually.of_forall fun _ =>
      ⟨hc (Fin.le_last _), hc (Fin.zero_le _)⟩)⟩
  refine ⟨⟨v, hb.l2⟩, ?_, ?_⟩
  · intro t
    let S := {i | t ≤ c i}
    change G.cut (idx ⁻¹' S) = (P.bandsSplit p x c hc X).part S
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he]
      simp [Split.part]
    obtain ⟨j,hj,hj'⟩ := exists_max_image S id (toFinite _) he
    have heq : S = Iic j := Set.ext fun i =>
      ⟨hj' i, fun h => le_trans (show t ≤ c j from hj) (hc h)⟩
    rw [heq]
    clear heq hj hj'
    induction j using Fin.lastCases with
    | last =>
      rw [eq_univ_of_forall (show ∀ i, i ∈ Iic (Fin.last n) from Fin.le_last)]
      simp [Split.part]
    | cast j =>
      rw [bandsSplit_threshold, ← ge_book, ← (P.book X (p.point x)).realizes.cut_ge]
      exact congrArg G.cut (Set.ext fun y => th y j)
  · rw [Score2.dist_eq]
    change (clip F K).d2 v ≤ _
    rw [(realizes_clip F K).d2 hr]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    refine le_trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) (integrable_const (δ^2))
      (Filter.Eventually.of_forall fun y => sq_le_sq' (abs_le.mp (err y)).1
        (abs_le.mp (err y)).2)) ?_
    rw [integral_const, Score.law_grid, Score.law_real_univ, Sb.rk_top, P.len_J, mul_pow,
      Real.sq_sqrt (Length.nonneg ..), smul_eq_mul]

public theorem splitAPI : SplitAPI where
  clip P X p x _ _ hB h hK := clip_bound P X p x hB h hK
  bands B _ hε := by
    rename_i ε
    let A := |B| + 1
    have hA : 0 < A := by unfold A; positivity
    let K := 4*A/ε
    have hK : 0 < K := by unfold K; positivity
    obtain ⟨n,c,idx,hc,hi,th,err⟩ := round_exists hK (half_pos hε)
    refine ⟨n,c,hc,?_⟩
    intro Ω ι _ C D _ _ _ _ _ P p x hb
    choose v hv hd using fun X => score_exist P X p x (half_pos hε) hc.antitone hi th err
    refine ⟨{
      split := P.bandsSplit p x c hc.antitone
      v := v
      natural _ _ := bandsSplit_natural ..
      stable := P.bandsSplit_stable p x c hc.antitone
      threshold := P.bandsSplit_threshold p x c hc.antitone
      ge_v := hv
      approx := fun X => ?_ }⟩
    have h : P.rate * p.dot x x ≤ A := hb.trans ((le_abs_self _).trans (by unfold A; linarith))
    refine (dist_triangle _ _ _).trans ((add_le_add (P.clip_bound X p x hA.le h hK)
      (hd X)).trans ?_)
    rw [show 2*A/K = ε/2 by dsimp [K]; field_simp; ring, ← mul_add, add_halves]

end OAI.NumberTheory.Langlands.Panel
