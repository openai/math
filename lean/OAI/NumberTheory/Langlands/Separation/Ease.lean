module

public import OAI.NumberTheory.Langlands.Recording.Ease
import OAI.NumberTheory.Langlands.DiffLaw
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.Probability.Langlands.CallSquare

/-!
# Clipping the antisymmetric component at a sign

In pair-grid coordinates, replace x,y at F,eF by x',y' at
T(F),eT(F). Preserve x+y=x'+y', gap ≤ L. Thus preserves mean.
Contraction in both norms by monotonicity, commutation with
constant shifts and preservation of mean, via stop-loss.
-/

open MeasureTheory

namespace OAI.NumberTheory.Langlands.Separation

open Probability.Langlands

open Score Recording

variable {L : ℝ}

private theorem e_scalar (hl : 0 ≤ L) (x y : ℝ) :
    let a := easeFn L (x,y)
    let b := easeFn L (y,x)
    a + b = x + y ∧ b ≤ a + L ∧
      L * (|x-a| + |y-b|) + (a*a + b*b) ≤ x*x + y*y := by
  dsimp [easeFn]
  rcases le_or_gt y (x-L) with h|h
  · rw [max_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_right (by linarith), min_eq_left (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    exact ⟨by ring, by linarith, by nlinarith [sq_nonneg (x-y-L)]⟩
  · rcases le_or_gt x (y-L) with h'|h'
    · rw [max_eq_right (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith), min_eq_right (by linarith),
        abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      exact ⟨by ring, by linarith, by nlinarith [sq_nonneg (y-x-L)]⟩
    · rw [max_eq_left (by linarith), min_eq_left (by linarith),
        max_eq_left (by linarith), min_eq_left (by linarith)]
      exact ⟨rfl, by linarith, by simp⟩

private theorem e_diag (hl : 0 ≤ L) (x) : easeFn L (x,x) = x := by
  linarith [(e_scalar hl x x).1]

private theorem continuous_e (L) : Continuous (easeFn L) := by
  unfold easeFn; fun_prop

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C] {X : C}
    (e : IsoA X X) (F : Score (Sb X))

private theorem e_lat (L) :
    ease e L F =
      ((F + e.score F).scale (1/2)).addConst (L/2) ⊓
        (F ⊔ ((F + e.score F).scale (1/2)).addConst (-L/2)) := by
  have a := F.realizes_fst (e.score F)
  have b := F.realizes_snd (e.score F)
  have c := (a.add b).scale (by norm_num : (0:ℝ) ≤ 1/2)
  refine (a.map2 b _ _ (continuous_e L)).eq_of
    ((c.addConst _).inf (a.sup (c.addConst _))) ?_
  intro p
  dsimp [easeFn]
  rw [min_comm]
  ring_nf

private theorem e_mono (L) : Monotone (ease e L) := by
  intro F G h
  rw [e_lat, e_lat]
  have u : F + e.score F ≤ G + e.score G := add_le_add h (e.rankHom.mapScore_mono h)
  have v (t) : ((F + e.score F).scale (1/2)).addConst t ≤
      ((G + e.score G).scale (1/2)).addConst t := by
    rw [addConst_eq_add, addConst_eq_add]
    exact add_le_add (scale_mono u _) le_rfl
  exact inf_le_inf (v _) (sup_le_sup h (v _))

private theorem e_l2 {F : Score (Sb X)} (L) (hf : F.L2) : (ease e L F).L2 := by
  rw [e_lat]
  have b : (e.score F).L2 := hf.mapScore _
  have c := (hf.add' b).scale' (1/2)
  exact (c.addConst' _).inf' (hf.sup' (c.addConst' _))

private theorem e_shift (L t) :
    ease e L (F.addConst t) = (ease e L F).addConst t := by
  have a := F.realizes_fst (e.score F)
  have b := F.realizes_snd (e.score F)
  rw [ease, show e.score (F.addConst t) = (e.score F).addConst t from
    e.rankHom.mapScore_addConst _ _]
  refine ((a.addConst t).map2 (b.addConst t) _ _ (continuous_e L)).eq_of
    ((a.map2 b _ _ (continuous_e L)).addConst t) ?_
  intro p
  dsimp [easeFn]
  rw [← min_add_add_right, ← max_add_add_right]
  ring_nf

private theorem e_real (L) :
    (F.pairGrid (e.score F)).Realizes (ease e L F) (easeFn L) :=
  (F.realizes_fst _).map2 (F.realizes_snd _) _ _ (continuous_e L)

variable {e} (he : e.symm = e) (hl : 0 ≤ L)

include he

private theorem e_real' (L) :
    (F.pairGrid (e.score F)).Realizes (e.score (ease e L F))
      (fun p => easeFn L (p.2,p.1)) := by
  have h : e.rankHom.mapScore (e.score F) = F := by
    change e.score (e.score F) = F
    nth_rw 1 [← he]
    simp
  unfold ease IsoA.score
  unfold IsoA.score at h
  rw [RankHom.mapScore_map2, h]
  exact (F.realizes_snd _).map2 (F.realizes_fst _) _ _ (continuous_e L)

variable {F}

include hl

private theorem e_mean (hf : F.L2) : (ease e L F).mean = F.mean := by
  have h : ease e L F + e.score (ease e L F) = F + e.score F :=
    ((e_real e F L).add (e_real' F he L)).eq_of
      ((F.realizes_fst _).add (F.realizes_snd _)) (fun p => (e_scalar hl p.1 p.2).1)
  have aux : ∀ {A : Score (Sb X)}, A.L2 → (A + e.score A).mean = A.mean + A.mean := by
    intro A ha
    simpa [IsoA.score] using mean_add ha.l1 (ha.mapScore e.rankHom).l1
  linarith [congrArg mean h, aux hf, aux (e_l2 e L hf)]

private theorem e_decay (hf : F.L2) :
    L * F.d1 (ease e L F) + (ease e L F).pair (ease e L F) ≤ F.pair F := by
  let G := ease e L F
  have hf' : (e.score F).L2 := hf.mapScore _
  have hg : G.L2 := e_l2 e L hf
  have hg' : (e.score G).L2 := hg.mapScore _
  have h : L * (F.d1 G + (e.score F).d1 (e.score G)) +
      (G.pair G + (e.score G).pair (e.score G)) ≤
      F.pair F + (e.score F).pair (e.score F) := by
    have a := F.realizes_fst (e.score F)
    have b := F.realizes_snd (e.score F)
    have c := e_real e F L
    have d := e_real' F he L
    unfold G
    rw [a.d1 c, b.d1 d, a.pair a, b.pair b, c.pair c, d.pair d]
    have m := ((a.integrable hf.l1).sub (c.integrable hg.l1)).abs
    have n := ((b.integrable hf'.l1).sub (d.integrable hg'.l1)).abs
    have aa := a.integrable_mul a hf hf
    have bb := b.integrable_mul b hf' hf'
    have cc := c.integrable_mul c hg hg
    have dd := d.integrable_mul d hg' hg'
    have mm := (m.add n).const_mul L
    erw [← integral_add aa bb, ← integral_add cc dd,
      ← integral_add m n, ← integral_const_mul, ← integral_add mm (cc.add dd)]
    exact integral_mono (mm.add (cc.add dd)) (aa.add bb)
      (fun p => (e_scalar hl p.1 p.2).2.2)
  simp only [IsoA.score, RankHom.d1_mapScore, RankHom.pair_mapScore,
    IsoA.scale_rankHom, one_mul] at h
  unfold G at h
  linarith

variable {G : Score (Sb X)}

private theorem e_sup (hf : F.L2) (hg : G.L2) :
    (ease e L F ⊔ ease e L G).mean ≤ (F ⊔ G).mean := by
  rw [← e_mean he hl (hf.sup' hg)]
  refine mean_monotone ((e_l2 e L hf).sup' (e_l2 e L hg)).l1
    (e_l2 e L (hf.sup' hg)).l1 ?_
  exact sup_le (e_mono e L le_sup_left) (e_mono e L le_sup_right)

omit he hl in
private theorem d1_form (hf : F.L2) (hg : G.L2) :
    F.d1 G = 2 * (F ⊔ G).mean - F.mean - G.mean := by
  have a := F.realizes_fst G
  have b := F.realizes_snd G
  have aa := a.integrable hf.l1
  have bb := b.integrable hg.l1
  have cc := ((a.sup b).integrable (hf.sup' hg).l1).const_mul (2:ℝ)
  rw [a.d1 b, (a.sup b).mean, a.mean, b.mean, ← integral_const_mul,
    ← integral_sub cc aa]
  erw [← integral_sub (cc.sub aa) bb]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change |p.1 - p.2| = 2 * _ - _ - _
  rcases le_total p.1 p.2 with h|h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

private theorem e_int (hf : F.L2) (hg : G.L2) :
    (∫ t in Set.Ioi 0, callPayoff ((ease e L F).diffLaw (ease e L G)) t) ≤
      ∫ t in Set.Ioi 0, callPayoff (F.diffLaw G) t := by
  have a := e_l2 e L hf
  have b := e_l2 e L hg
  refine integral_mono (integrableOn_callPayoff (memLp_diffLaw a b) _)
    (integrableOn_callPayoff (memLp_diffLaw hf hg) _) fun t => ?_
  rw [callPayoff_diffLaw a.l1 b.l1, callPayoff_diffLaw hf.l1 hg.l1,
    ← e_shift, e_mean he hl (hg.addConst' t)]
  exact sub_le_sub (e_sup he hl hf (hg.addConst' t)) le_rfl

private theorem e_d2 (hf : F.L2) (hg : G.L2) :
    (ease e L F).d2 (ease e L G) ≤ F.d2 G := by
  apply le_of_sq_le_sq _ (d2_nonneg ..)
  rw [d2_sq_eq_diffLaw, d2_sq_eq_diffLaw,
    integral_sq_eq_callPayoff (memLp_diffLaw (e_l2 e L hf) (e_l2 e L hg)),
    integral_sq_eq_callPayoff (memLp_diffLaw hf hg), map_neg_diffLaw, map_neg_diffLaw]
  exact mul_le_mul_of_nonneg_left (add_le_add (e_int he hl hf hg)
    (e_int he hl hg hf)) (by norm_num)

omit he hl in
private theorem loss_iff :
    (∀ t, F.ge (t+L) ≤ G.ge t) ↔ F ≤ G.addConst L := by
  constructor
  · intro h t
    simpa using h (t-L)
  · intro h t
    simpa using h (t+L)

omit he hl

include he hl in
private theorem e_spec : EaseSpec e L where
  fixs {F} h := by
    rw [ease, h]
    exact (F.realizes.map2 F.realizes _ _ (continuous_e L)).eq_of
      F.realizes (fun x => e_diag hl x)
  range {F} h := by
    have g : (e.score F).InRange (-1) 1 := h.mapScore _
    simpa only [ease, e_diag hl] using h.map2 g _ (easeFn_mono L)
  loss F := by
    rw [loss_iff, (e_real' F he L).le_iff ((e_real e F L).addConst L)]
    exact Filter.Eventually.of_forall fun p => (e_scalar hl p.1 p.2).2.1
  loss_pres h := by
    rw [loss_iff, ← e_shift]
    exact e_mono e L (loss_iff.mp h)
  nd1 hf hg := by
    unfold nd1
    rw [d1_form (e_l2 e L hf) (e_l2 e L hg), d1_form hf hg,
      e_mean he hl hf, e_mean he hl hg]
    exact div_le_div_of_nonneg_right (by linarith [e_sup he hl hf hg]) (rk_nonneg _)
  nd2 hf hg := div_le_div_of_nonneg_right (e_d2 he hl hf hg) (Real.sqrt_nonneg _)
  decay hf := by
    unfold nd1 npair
    rw [← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right (e_decay he hl hf) (rk_nonneg _)

public theorem hasEase : HasEase where
  spec _ he _ hl := e_spec he hl

end OAI.NumberTheory.Langlands.Separation
