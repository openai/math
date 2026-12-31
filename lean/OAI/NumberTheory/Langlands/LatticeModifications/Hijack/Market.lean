module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Plot
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Sort
import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Needle
public import OAI.NumberTheory.Langlands.Fr.FramedAPI
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.StepOn.Calculus
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Exact geometry quotes from the hijack plot
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Pin Digit Real Fr Traj Rates _root_.MeasureTheory
set_option autoImplicit false

universe u
namespace Plot

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {y : Traj p ι} {J : Pin} {B : ℝ} {m : Micro} {u : ℝ}
  (P : Plot y J B m u)

local notation "L" => Rates.span m u
local notation "g" => P.E.geom

abbrev Safe (x : Traj p ι) := Camouflaged P.E P.lo P.hi L x

lemma safeB {x} (h : P.Safe x) : P.E.Bounds x L :=
  ⟨h.eq,h.step,P.loB.le,P.hiB.lower.trans h.lower,h.upper.trans P.loB.upper⟩

def price := Fr.rate P.E.g P.pick
def diff := P.E.base - P.price

def ask (t c : ℝ) : Quote P.E :=
  ⟨t, P.E.path P.pick t ⊓ P.E.path y.M c⟩

lemma band_int (op : J.Open) :
    IntegrableOn (band J p) (slit p) := by
  have h : StepOn (band J p) (slit p) := by
    classical
    exact (step_on op p).map (fun b => if b then 1 else 0)
  exact h.integrableOn_Ioc

def arc (J : Pin) (p : Nat.Primes) := ∫ v in slit p, band J p v

lemma arc_le (op : J.Open) (hs : J.hi ≤ J.lo * p) : J.width ≤ J.hi * arc J p := by
  have h := totals_pitch op hs
  rw [arc, ← integral_const_mul, ← h.eq]
  refine setIntegral_mono_on h.int ((band_int op).const_mul _) measurableSet_Ioc (fun v _ => ?_)
  unfold band
  by_cases hv : J.On p v
  · rw [pitch_on hv, ite_eq_left hv, mul_one]
    exact hv.2
  · rw [pitch_off hv, ite_eq_right hv, mul_zero]

variable [Fr.API p] [ShellAPI]

omit [ShellAPI] in
lemma diff_mem : P.diff ∈ Set.Icc 0 B :=
  ⟨sub_nonneg.mpr (by
    rw [← P.rate]
    exact P.pick_lower.rate_le P.pos P.center.step P.step_pick _),
   le_trans (sub_le_sub le_rfl (P.pick_upper.rate_le P.pos P.step_pick P.step P.E.g)) P.narrow⟩

lemma mirror : Mirror g L P.price P.E.base (P.E.path P.pick) (P.E.path y.M) := by
  rw [← P.rate]
  have hb := (P.safeB P.center).bounds
  exact ⟨path_ray P.bounds, path_ray hb,
    fun h => (P.pick_lower.mono h.2).path_gap (hb.mono h.2) (P.bounds.mono h.2) h.1⟩

variable {t c d : ℝ} {x : Traj p ι}

lemma safeFit (h : P.Safe x) (ht : t ∈ Set.Icc 0 L) :
    P.E.Fits P.lo P.hi t (P.E.path x.M t) := by
  have b := (P.safeB h).bounds.mono ht.2
  have hl := P.loB.mono ht.2
  have hh := P.hiB.mono ht.2
  exact ⟨ht.1, b.path_window ht.1, hl, hh,
    (h.upper.mono ht.2).path_gap b hl ht.1, (h.lower.mono ht.2).path_gap hh b ht.1⟩

lemma fit (ht : FrameFit m u t c) : P.E.Fits P.lo P.hi t (P.ask t c).pay := by
  obtain ⟨ht,hc⟩ := ht
  have hl := P.loB.mono ht.2
  have hh := P.hiB.mono ht.2
  have w := P.mirror.window ht hc
  refine ⟨ht.1,w,hl,hh,?_,?_⟩
  · have hp := P.bounds.mono ht.2
    exact (g).gap_zero_trans w.valid (hp.path_valid ht.1) (hl.path_valid ht.1)
      ((g).gap_of_le w.valid (hp.path_valid ht.1) inf_le_left)
      (((P.pick_upper.trans P.back).mono ht.2).path_gap hp hl ht.1)
  · have hf := P.safeFit P.center ht
    exact (g).gap_zero_trans (hh.path_valid ht.1) hf.window.valid w.valid hf.hi_gap
      (P.mirror.glaze ht hc)

open scoped Matrix.Norms.Operator in
lemma hears (h : P.Safe x) (ht : FrameFit m u t c) (k)
    (hk : (g).gap (P.E.path x.M t) (P.ask t c).pay = P.diff * (c-t) - k) :
    (P.ask t c).Heard m u 0 x k := by
  have clear : (P.ask t c).Clear m.coarse L x :=
    ⟨P.safeB h, P.lo,P.hi,P.bracket,P.fit ht, P.safeFit h ⟨P.pos.le,le_rfl⟩,
      P.safeFit h ⟨(half_pos P.pos).le,half_le_self P.pos.le⟩⟩
  refine ⟨x,1,.refl .., by simp, clear, ?_⟩

  have e : (g).cost (P.ask t c).pay = _ := P.mirror.cost ht.1 ht.2
  rw [(g).gap_via_cost_sup (P.safeFit h ht.1).window.valid (P.fit ht).window.valid,
    sup_comm, e, diff] at hk
  change k = (g).cost ((P.ask t c).pay ⊔ P.E.path x.M t) - P.E.base * t
  linarith only [hk]

lemma hears_hit (h : P.Hit t c d x) (ht : FrameFit m u t c) :
    (P.ask t c).Heard m u 0 x (P.diff * (c-t) - arc J p*t + J.width*d) := by
  apply P.hears h.safe ht
  obtain ⟨ht,hc⟩ := ht
  have hx := P.safeFit h.safe ht
  have hs : c ∈ Set.Icc 0 L := ⟨hc.1,hc.2.trans ht.2⟩
  have hy := P.safeFit P.center hs
  have hb := P.safeB h.safe
  have sub : (g).gap (P.E.path x.M t) (P.E.path y.M c) = 0 :=
    (g).gap_zero_trans hx.window.valid (P.safeFit h.safe hs).window.valid hy.window.valid
      ((path_ray hb.bounds).gap hc.1 hc.2 ht.2)
      (h.close.path_gap (hb.bounds.mono hs.2) ((P.safeB P.center).bounds.mono hs.2) hc.1)
  change (g).gap _ (P.E.path P.pick t ⊓ P.E.path y.M c) = _
  rw [gap_meet_eq _ hx.window.valid (P.mirror.top.window ht).valid hy.window.valid sub]
  have e : (g).gap (P.E.path x.M t) (P.E.path P.pick t) =
      ∫ v in slit p, t * band J p v - d * J.pitch p v :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hv => P.gap_point h ht hv)
  have k := totals_pitch P.op P.short
  rw [e, integral_sub ((band_int P.op).const_mul t) (k.int.const_mul d),
    integral_const_mul, integral_const_mul, k.eq, arc]
  ring

def offer : Offer P where
  ask := P.ask
  diff := P.diff
  area := arc J p
  diff_mem := P.diff_mem
  area_le := arc_le P.op P.short
  time _ _ := rfl
  pair ht ht' := ⟨_,_,P.bracket,P.fit ht,P.fit ht'⟩
  norm ht := by
    dsimp only [Quote.normSq,ask]
    rw [P.mirror.norm ht.1 ht.2, diff]
    ring
  metric ht ht' := by
    dsimp only [Quote.sq,ask]
    rw [diff]
    linarith only [P.mirror.metric ht.1 ht.2 ht'.1 ht'.2]
  self ht := P.hears P.center ht _ (by rw [sub_self]; exact P.mirror.glaze ht.1 ht.2)
  hit ht hit := P.hears_hit hit ht

end Plot

public theorem offerAPI (p : Nat.Primes) [Fr.API p] [ShellAPI] : OfferAPI p where
  offer P := ⟨P.offer⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
