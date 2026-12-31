module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Spark
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NarrowAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.EntropyTensorBasic
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Narrowing achieves the panel Spark
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN Lab Real Compression

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes} {G : Geo K}
  {Q : Choir A G p} {t : Tuner} {s : ℝ} {m : Micro} {ι : Type} [Fintype ι]

lemma Budget.body_le (h : Budget m s) (hs : Big s) (hm : BrashM m) :
    body s ≤ m.coarse := by
  growth unfold [body,pot,Micro.coarse,Micro.bandwidth] [hs,h.tiny hs,hm]

namespace Narrow

private lemma rate_equip {H : Geo finiteKit} {r : ℝ}
    (hm : BrashM m) (hd : (Nat.card ι : ℝ) ≤ m.lg)
    (hc : log (Nat.card m.msgLab) ≤ m.lg^220) (hg : Good H r) :
    rate H (m.equip ι) ≤ r*m.M^(0.02 : ℝ) := by
  have hu : (m.trunc : ℝ) ≤ m.lg := by
    rw [Micro.trunc]
    push_cast
    have hp : 0 ≤ log (log m.lg) := by growth [hm]
    growth [hm,Nat.floor_le hp]
  have hb : ∀ j, rate H (m.box ι j).noise.lab ≤ r*m.lg^3 := by
    intro j
    rw [hg.rate]
    apply mul_le_mul_of_nonneg_left _ hg.pos.le
    -- As CampusGain
    change log (Nat.card (ι → Fin (((2 : ℕ+) ^ j.1.val).val * ((2 : ℕ+) ^ j.2.val).val))) ≤ _
    rw [Nat.card_fun,Nat.card_fin]
    simp only [PNat.pow_coe, PNat.val_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← pow_add,
      log_pow, Nat.cast_add]
    have h₁ : (j.1.val : ℝ) ≤ m.lg := le_trans (by exact_mod_cast j.1.isLt.le) hu
    have h₂ : (j.2.val : ℝ) ≤ m.lg := le_trans (by exact_mod_cast j.2.isLt.le) hu
    growth [h₁,h₂,hd,hm]
  rw [rate_prod,rate_parts H (.fpi _),hg.rate m.msgLab]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc hg.pos.le)
    (Finset.sum_le_sum fun j _ => hb j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Micro.Spare, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  growth [hm,hu,hg.pos]


variable [DecidableEq ι]

abbrev reading (t : Tuner) (ι : Type) [Fintype ι] (s : ℝ) (k : ℕ) (b : ℝ) :=
  (Ink.msg t ι s k).weight + Fintype.card ι * b

structure Fired (f : Panel (m.equip ι) (letter t ι s)) (k : ℕ) (b : ℝ)
    (fineBit : Bool) : Prop where
  fast : BrashM m
  big : Big s
  budget : Budget m s
  loud : Resonant m
  fineR : Ripe m (fine t ι m fineBit)
  ripe : RipeAt (Ink.zoom s) (body s) (Ink.msg t ι s k)
  size : log (Nat.card (letter t ι s)) ≤ s^(1.5 : ℝ)
  resonant : Resonant (Ink.zoom s)
  center : f.center = cap s ^ 10000 * reading t ι s k b
  works : Works f.screen fineBit k

namespace Fired

variable {f : Panel (m.equip ι) (letter t ι s)} {k : ℕ} {b : ℝ} {fineBit : Bool}
  (h : Fired f k b fineBit)
  {r : PosReal} (hq : Q.Valid)

include h hq

lemma sized : f.Sized (G.pull (A r)) m (cap s) r where
  fast := h.fast
  cash := h.budget.brash h.big
  pos := r.prop
  wide := by
    refine le_trans ?_ (rate_equip h.fast h.fineR.dim_le h.fineR.size (hq.good r))
    rw [rate_gate _ f.screen,rate_prod]
    exact le_add_of_nonneg_left (rate_nonneg ..)
  small := by
    rw [(hq.good r).rate]
    exact mul_le_mul_of_nonneg_left
      (h.size.trans (by growth unfold [cap,pot] [h.big])) r.prop.le

variable [SpliceAPI] [ThermalAPI] [ThermalNaturalAPI]

lemma spark (cal : cLen (G.pull (A 1)) 1 = b)
    {T : Traj p ι} (hs : T.Sane) (hb : T.Bounded (body s)) :
    let H := G.pull (A r)
    let x : Echo H (m.equip ι) :=
      (RateAtlas.Family.beamTens (Q.sing m (fine t ι m fineBit) T) (m.hum _)).take r
    let y : Echo H (letter t ι s) := (Q.sing (Ink.zoom s) (Ink.msg t ι s k) T).take r
    ∃ i z, f.Spark m (cap s) r (reading t ι s k b) x y i z := by
  intro H x y
  have hsized : f.Sized H m (cap s) r := h.sized hq
  obtain ⟨i,z,a⟩ := h.works (hq.player r) T hs hb
  have hcal : cLen H r = b := (hq.sameConstants r 1).cLen_eq.trans cal
  have hx := hq.inTune h.loud h.fineR hs (hb.mono (h.budget.body_le h.big h.fast))
  have hy := hq.inTune h.resonant h.ripe hs hb

  have gap : 200000 * s^(0.001 : ℝ) ≤ s^(0.225 : ℝ) := by growth [h.big]
  let w (d) := push f.screen (input t m fineBit (Q.model r) T d)
  have ex {d} (hd : 0 ≤ d) :
      dist ((x.push f.screen).dir.ray 0 d) (w d) ≤ 5*m.soot*d*√r := by
    rw [RayBeam.dir_ray _ hd]
    let b := m.hum (R:=A) (G:=G) ι
    change dist (push f.screen (_ ⊗ₑ (b.point d r))) (push f.screen _) ≤ _
    rw [hq.hum m ι hd,dist_push,input,Micro.thermals,dist_tens_tens_right]
    exact hx.error r hd
  refine ⟨i,z,hsized,h.center, ⟨?_,?_⟩, ⟨?_,?_⟩⟩
  · intro d hd
    rw [mul_zero,sub_zero,beta,abs_neg]
    have abs_le_abs_sub_add_abs (x y : ℝ) : |x| ≤ |x-y|+|y| := by
      simpa using abs_sub_le x y 0
    refine (abs_le_abs_sub_add_abs _ (entropy (.snd ..) (w d))).trans ?_
    refine (add_le_add ((abs_entropy_sub ..).trans
      (mul_le_mul_of_nonneg_right (ex hd) (sqrt_nonneg _))) (a hd).1).trans ?_
    growth unfold [Panel.wax,Micro.soot] [h.fast,r.prop,hd,hsized.wide,rate_nonneg H f.pad]
  · intro d hd
    rw [readDir_ray _ _ hd.le,readLine_snd,tensDir_ray,Tits.zero_ray]
    refine (dist_triangle _ (heat (.snd ..) (w d) d) _).trans ?_
    refine (add_le_add ((dist_heat_le ..).trans (ex hd.le)) (a hd.le).2.1).trans ?_
    growth unfold [Panel.wax,Micro.soot] [h.fast,r.prop,hd]
  · intro d hd
    rw [beta, ← abs_neg, neg_sub', neg_neg, ← mul_assoc, mul_comm d,
        reading, ← hcal, sub_neg_eq_add]
    refine (a hd).2.2.1.trans ?_
    growth unfold [Panel.wick,cap,pot] [h.big,gap,r.prop,hd]
  · intro d hd
    rw [readDir_ray _ _ hd.le,readLine_fst,tensDir_ray,anchor,ray_warm,y.dir_ray hd.le]
    let w := played (Q.model r) (Ink.msg t ι s k) T.Λ T.M d
    refine (dist_triangle _ (warm w d ⊗ₑ z.ray 0 d) _).trans ?_
    rw [dist_tens_tens_right,dist_warm,dist_comm w]
    refine (add_le_add (a hd.le).2.2.2 (hy.error r hd.le)).trans ?_
    growth unfold [Panel.wick,cap,pot,Micro.soot] [h.big,gap,r.prop,hd,Ink.zoom_lg h.big.1]

end Fired
end Narrow
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
