module

public import OAI.NumberTheory.Langlands.CarryDefs
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.ScoreClip
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Tail bounds on L² flags
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Score2

open MeasureTheory

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {F G : Score2 L} {A B : ℝ}

/-- Clip scores symmetrically. -/
@[expose]
def cap (F : Score2 L) (A : ℝ) : Score2 L :=
  (F ⊓ constant A) ⊔ constant (-A)

private theorem clip_mul_aux (x y : ℝ) (ha : 0 ≤ A) (hb : 0 < B) :
    |max (min x A) (-A) * y - max (min x A) (-A) * max (min y B) (-B)| ≤ A / B * (y*y) := by
  rw [← mul_sub, abs_mul, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul _ _ (abs_nonneg _) ha
  · refine abs_le.mpr ⟨le_max_right .., max_le (min_le_right ..) (by linarith)⟩
  · rw [le_div_iff₀ hb, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb]
    simp only [min_def,max_def]
    split_ifs with h <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (y-B), sq_nonneg (y+B)]

theorem cap_pair_error (F G : Score2 L) (ha : 0 ≤ A) (hb : 0 < B) :
    |pairing (F.cap A) G - pairing (F.cap A) (G.cap B)| ≤ A / B * dist G 0 ^ 2 := by
  let D := F.pairGrid G
  have hg : D.Realizes G Prod.snd := Score.realizes_snd ..
  have hu : D.Realizes (F.cap A) (fun x => max (min x.1 A) (-A)) :=
    ((Score.realizes_fst ..).inf (D.realizes_constant _)).sup (D.realizes_constant _)
  have hv : D.Realizes (G.cap B) (fun x => max (min x.2 B) (-B)) :=
    (hg.inf (D.realizes_constant _)).sup (D.realizes_constant _)
  have h1 := hu.integrable_mul hg (F.cap A).l2 G.l2
  have h2 := hu.integrable_mul hv (F.cap A).l2 (G.cap B).l2
  rw [← pairing_self, pairing_eq, pairing_eq, pairing_eq, hu.pair hg, hu.pair hv, hg.pair hg,
    ← integral_sub h1 h2, ← integral_const_mul]
  exact (abs_integral_le_integral_abs.trans (integral_mono (h1.sub h2).abs
    ((hg.integrable_mul hg G.l2 G.l2).const_mul _) fun _ => clip_mul_aux _ _ ha hb))

namespace Thin

theorem nonneg (h : F.Thin A) : 0 ≤ A := dist_nonneg.trans h.1

theorem mono (h : F.Thin A) (hab : A ≤ B) : F.Thin B := by
  refine ⟨h.1.trans hab, fun t ht => (h.2 t ht).trans ?_⟩
  have := h.nonneg
  gcongr

theorem cap (h : F.Thin A) (ht : 0 < B) : dist F (F.cap B) ≤ A ^ 2 / B := h.2 _ ht

theorem eq_zero (h : F.Thin 0) : F = 0 := dist_le_zero.mp h.1

end Thin

private theorem thin_closed (F : Score2 L) : IsClosed {a | F.Thin a} := by
  simp only [Thin, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_le continuous_const continuous_id).inter <| isClosed_iInter fun i =>
    isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

theorem Thin.best (h : F.Thin A) : F.Thin F.thickness :=
  (thin_closed F).csInf_mem ⟨_,h⟩ ⟨0,fun _ h => Thin.nonneg h⟩

theorem Thin.thickness_le (h : F.Thin A) : F.thickness ≤ A :=
  csInf_le ⟨0,fun _ h => Thin.nonneg h⟩ h

theorem thickness_nonneg (F : Score2 L) : 0 ≤ F.thickness :=
  Real.sInf_nonneg fun _ h => Thin.nonneg h

variable {r : ℝ}

theorem ge_cap (F : Score2 L) (t : ℝ) :
    (F.cap A).ge t = if t ≤ -A then ⊤ else if t ≤ A then F.ge t else ⊥ := by
  exact Score.ge_clip _ _ _ _

theorem range_cap (ha : 0 ≤ A) (F : Score2 L) : (F.cap A).InRange (-A) A :=
  Score.inRange_clip _ (by linarith)

theorem cap_eq_self (h : F.InRange (-A) A) : F.cap A = F := by
  ext
  exact congrArg (fun g : Score L => g.ge _) h.clip_eq

theorem zero_inRange (ha : 0 ≤ A) : (0 : Score2 L).InRange (-A) A :=
  (show (0 : Score2 L).InRange 0 0 from ⟨le_rfl,le_rfl⟩).mono (neg_nonpos.mpr ha) ha

theorem dilate_ge (F : Score2 L) (hr : 0 < r) (t : ℝ) :
    (dilate r F).ge t = F.ge (t / r) := by
  rw [dilate_eq]
  exact Score.ge_scale _ hr _

theorem cap_dilate (F : Score2 L) (hr : 0 < r) :
    (dilate r F).cap A = dilate r (F.cap (A / r)) := by
  ext t
  rw [ge_cap, dilate_ge _ hr, dilate_ge _ hr, ge_cap,
    ← neg_div]
  simp only [div_le_div_iff_of_pos_right hr]

theorem cap_zero (ha : 0 ≤ A) : (0 : Score2 L).cap A = 0 := by
  exact cap_eq_self (zero_inRange ha)

theorem thin_zero : (0 : Score2 L).Thin 0 := by
  refine ⟨by simp, fun t ht => ?_⟩
  change dist _ ((0 : Score2 L).cap t) ≤ _
  simp [cap_zero ht.le]

@[simp] theorem thickness_zero : (0 : Score2 L).thickness = 0 :=
  thin_zero.thickness_le.antisymm (thickness_nonneg _)

theorem Thin.dilate (h : F.Thin A) (hr : 0 ≤ r) : (dilate r F).Thin (r * A) := by
  rcases hr.eq_or_lt with rfl|hr'
  · simpa using thin_zero
  constructor
  · rw [dist_dilate_zero _ hr]
    exact mul_le_mul_of_nonneg_left h.1 hr
  · intro t ht
    change dist _ (Score2.cap _ _) ≤ _
    rw [cap_dilate _ hr', dist_dilate _ _ hr]
    apply (mul_le_mul_of_nonneg_left (h.cap (by positivity)) hr).trans
    rw [div_div_eq_mul_div]
    exact le_of_eq (by ring)

private theorem thick_le_of (hz : 0 ≤ B) (h : ∀ a, F.Thin a → F.Thin B) :
    F.thickness ≤ B := by
  by_cases hh : {a | F.Thin a}.Nonempty
  · obtain ⟨a,ha⟩ := hh
    exact (h a ha).thickness_le
  · rw [thickness, Set.not_nonempty_iff_eq_empty.mp hh, Real.sInf_empty]
    exact hz

theorem thickness_dilate (F : Score2 L) (hr : 0 ≤ r) :
    (dilate r F).thickness = r * F.thickness := by
  rcases hr.eq_or_lt with rfl|h
  · simp
  have back {A} (ha : (dilate r F).Thin A) : F.Thin (r⁻¹ * A) := by
    have h' := ha.dilate (inv_nonneg.mpr hr)
    rwa [dilate_dilate _ (inv_nonneg.mpr hr) hr, inv_mul_cancel₀ h.ne', one_dilate] at h'
  apply le_antisymm
  · apply thick_le_of (mul_nonneg hr F.thickness_nonneg)
    intro a ha
    exact (back ha).best.dilate hr
  · rw [← le_inv_mul_iff₀ h]
    apply thick_le_of (mul_nonneg (inv_nonneg.mpr hr) (thickness_nonneg _))
    intro a ha
    exact back (ha.dilate hr).best

theorem cap_dist_zero (F : Score2 L) (ha : 0 ≤ A) :
    dist (F.cap A) 0 ≤ dist F 0 := by
  have hd : dist (F.cap A) ((0 : Score2 L).cap A) ≤ dist F 0 := dist_clip_clip_le ..
  rwa [cap_zero ha] at hd

theorem Thin.tail (h : F.Thin A) (hr : 0 < r) :
    dist F (F.cap (A / r)) ≤ r * A := by
  rcases h.nonneg.eq_or_lt with rfl|ha
  · simp [h.eq_zero, cap_zero le_rfl]
  · exact (h.cap (by positivity)).trans (le_of_eq (by field_simp))

/-- A thin flag paired with an arbitrary flag: cutting off the second flag
at height `1/r²` costs at most `3rA`. -/
theorem Thin.cut_pair (h : F.Thin A) (hr : 0 < r) (hg : dist G 0 ≤ 1) :
    |pairing F G - pairing F (G.cap (1/r^2))| ≤ 3 * r * A := by
  have ha := h.nonneg
  let F' := F.cap (A/r)
  let G' := G.cap (1/r^2)
  have h0 : |pairing F' G - pairing F' G'| ≤ r * A := by
    calc
      _ ≤ A/r/(1/r^2) * dist G 0 ^ 2 := cap_pair_error _ _ (by positivity) (by positivity)
      _ ≤ A/r/(1/r^2) * 1 ^ 2 := by gcongr
      _ = r * A := by field_simp
  have h1 (Z : Score2 L) (hz : dist Z 0 ≤ 1) : |pairing F Z - pairing F' Z| ≤ r * A :=
    (abs_pairing_sub_le F F' Z).trans <| by
      nth_rw 1 [← mul_one (r * A)]
      exact mul_le_mul (h.tail hr) hz dist_nonneg (by positivity)
  have h2 := h1 G' ((cap_dist_zero _ (by positivity)).trans hg)
  change |pairing F G - pairing F G'| ≤ _
  exact abs_le.mpr (by
    constructor <;> linarith [abs_le.mp h2, abs_le.mp h0, abs_le.mp (h1 G hg)])

theorem cap_tail_integral (F : Score2 L) (a : ℝ) :
    Integrable (fun x => (x - max (min x a) (-a)) ^ 2) F.law ∧
      dist F (F.cap a) ^ 2 = ∫ x, (x - max (min x a) (-a)) ^ 2 ∂F.law := by
  let D := F.pairGrid F
  have rf : D.Realizes F Prod.fst := Score.realizes_fst ..
  have rg : D.Realizes (F.cap a) (fun x => max (min x.1 a) (-a)) :=
    (rf.inf (D.realizes_constant _)).sup (D.realizes_constant _)
  rw [rf.law]
  constructor
  · rw [integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
    exact ((rf.memLp F.l2).sub (rg.memLp (F.cap a).l2)).integrable_sq
  · rw [integral_map measurable_fst.aemeasurable (by fun_prop),
      dist_eq, rf.d2 rg, Real.sq_sqrt]
    positivity

private theorem tail_mass (h : F.Thin A) (hk : 0 < r) {s : Set ℝ} (hs : MeasurableSet s)
    (hr : ∀ x ∈ s, r ≤ |x|) :
    F.law.real s ≤ 16 * (A/r)^4 := by
  let a := r/2
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hi,he⟩ := F.cap_tail_integral a
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos ha)).mp
  calc
    _ = ∫ x, s.indicator (fun _ => a^2) x ∂F.law := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
    _ ≤ dist F (F.cap a) ^ 2 := by
      rw [he]
      refine integral_mono ((integrable_const _).indicator hs) hi fun x => ?_
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
        refine sq_le_sq.mpr ?_
        rw [abs_of_pos ha]
        rcases le_abs.mp (hr x hx) with h'|h'
        · apply le_trans _ (le_abs_self _)
          rw [min_eq_right (by dsimp [a]; linarith), max_eq_left (by linarith)]
          dsimp [a]; linarith
        · apply le_trans _ (neg_le_abs _)
          linarith [le_max_right (min x a) (-a), show r = a + a by dsimp [a]; ring]
      · rw [Set.indicator_of_notMem hx]; positivity
    _ ≤ (A^2/a)^2 := by gcongr; exact h.cap ha
    _ = _ := by dsimp [a]; field_simp; ring

theorem Thin.cap_rank_error (h : F.Thin A) (hk : 0 < r) (t : ℝ) :
    rdist (F.ge t) ((F.cap r).ge t) ≤ 16 * (A/r)^4 := by
  rw [ge_cap, rdist_eq]
  split
  · rename_i ht
    have hm := tail_mass h hk (s := (Set.Ici t)ᶜ) measurableSet_Ici.compl
      (fun x hx => by have : x < t := not_le.mp hx; linarith [neg_le_abs x])
    rw [measureReal_compl measurableSet_Ici] at hm
    simpa using hm
  split
  · simp only [sup_idem, inf_idem, sub_self]; positivity
  · rename_i ht
    have hm := tail_mass h hk (s := Set.Ici t) measurableSet_Ici
      (fun x hx => ((not_le.mp ht).le.trans hx).trans (le_abs_self _))
    simpa using hm

/-- One-scale version of `Thin`. -/
structure Taper (F : Score2 L) (r A : ℝ) : Prop where
  norm : dist F 0 ≤ A
  tail : dist F (F.cap (A/r)) ≤ r * A

theorem Thin.taper (h : F.Thin A) (hr : 0 < r) : F.Taper r A :=
  ⟨h.1, h.tail hr⟩

namespace Taper

theorem nonneg (h : F.Taper r A) : 0 ≤ A := dist_nonneg.trans h.norm

theorem eq_zero (h : F.Taper r 0) : F = 0 := dist_le_zero.mp h.norm

theorem unit (h : F.Taper r A) (hr : 0 < r) (ha : 0 < A) :
    (dilate A⁻¹ F).Taper r 1 := by
  constructor
  · rw [dist_dilate_zero _ (by positivity), inv_mul_le_iff₀ ha, mul_one]
    exact h.norm
  · rw [cap_dilate _ (by positivity), dist_dilate _ _ (by positivity),
      inv_mul_le_iff₀ ha, show 1 / r / A⁻¹ = A / r by field_simp, mul_one, mul_comm A r]
    exact h.tail

theorem cap_norm (h : F.Taper r A) (hr : 0 < r) : dist (F.cap (A/r)) 0 ≤ A :=
  (F.cap_dist_zero (div_nonneg h.nonneg hr.le)).trans h.norm

end Taper

end OAI.NumberTheory.Langlands.Score2
