module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.DiskAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.GraphZero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TicksAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.TicksCredible
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.RebaseBlend
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SeatEval
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.MarkLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ReedTrial
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.CouponPay
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Winding payment, given the disk theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Arith Price

variable [HaveSun] [EvalRank]

section
variable {R : Arith} [R.Full]
    {u : R.Place} {s : Specialization u} [s.Good] {K : GField}
    {X Y : Row R.B} {M : K.G → Score2 Y.bdl.Cut}
    {p : Nat.Primes} {σ : u.Eval → FinPlace K}
    {b : ℝ} {I : FBand b} {w L : ℝ}
    {P : Profile K.G → X.bdl.Cut}

open ProbabilityTheory

private lemma from_bank (h : LossSlots s X.bdl 1 w P σ)
    (hs : Sectors σ p) (hp : I.len ≤ logPrime p)
    (hr : ∀ e : u.Eval, s.ReadPair e.len X.bdl Y.bdl)
    (hL : 0 < L) (hy : Y.dim = 1)
    (hc : ∀ i, Y.bdl.ClearRay (M i))
    (hm : ∀ i, (M i).toScore.law = gaussianReal 0 1)
    (e : u.Eval) (y : e.system Y)
    (hz : ∀ (J : FBand b) i f,
      (s.evalSolar e).ticks (X*Y) (e.system.mul 0 y) (piece X.bdl Y.bdl P J i f (M i)) = 0)
    (hb : ∀ Qy : Prism Y.bdl.Cut (⟨y⟩ : e.Total Y), (s.prismEval e Y).Rebases Qy →
      ReedBank X.bdl Y.bdl (e.system.product X Y) (s.prismEval e X) Qy P M
        (bandKernel (σ e)) L I)
    {a f} (hf : Eligible (G := K.G) I w L a f) :
    Pays X.bdl Y.bdl P M (s.lossAt e.len)
      ((s.evalSolar e).ticks (X*Y) (e.system.mul 0 y)) I f := by
  have := BTMetric.rankCC (e.Total Y)
  have := BTMetric.rankCC (e.Total (X*Y))
  have := BTMetric.rankCC (e.Total X)
  obtain ⟨Qy,hQy⟩ := (s.prismEval e Y).exists_rebase ⟨y⟩
  obtain ⟨Q,hQ⟩ := (s.prismEval e (X*Y)).exists_rebase ((e.system.product X Y).mul 0 ⟨y⟩)

  have blends : Blends X.bdl Y.bdl (e.system.product X Y) (s.prismEval e X) Qy Q :=
    Specialization.blend_rebase_eval (Prism.rebases_self _) hQy hQ
  rw [s.ticks_eval] at hz ⊢
  refine ((hb Qy hQy).trial blends (graph_bandKernel _) hL ?_ ?_).pays h (hr e)
    (fun _ => by rwa [hs.prime]) hc hm (s.prismEval_model e (X*Y)) hQ hz hf
  · exact h.slot_zero
  · simpa using hy

variable [LMS.JTheory.{0}] [ReadKit] [R.Excess]

private lemma all_from_bank (h : LossSlots s X.bdl 1 w P σ)
    (hs : Sectors σ p) (hp : I.len ≤ logPrime p)
    (hL : 0 < L) (hn : Y.bdl.Neutral) (hy : Y.dim = 1)
    (hc : ∀ i, Y.bdl.ClearRay (M i))
    (hm : ∀ i, (M i).toScore.law = gaussianReal 0 1)
    {z : u.system Y} {y} (hz : u.sections.Rel z y)
    (hzero : ∀ (e : u.Eval) (J : FBand b) i f,
      (s.evalSolar e).ticks (X*Y) (e.system.mul 0 (y e))
        (piece X.bdl Y.bdl P J i f (M i)) = 0)
    (hb : ∀ e : u.Eval, ∀ Qy : Prism Y.bdl.Cut (⟨y e⟩ : e.Total Y),
      (s.prismEval e Y).Rebases Qy →
      ReedBank X.bdl Y.bdl (e.system.product X Y) (s.prismEval e X) Qy P M
        (bandKernel (σ e)) L I)
    {a f} (hf : Eligible (G := K.G) I w L a f) :
    Pays X.bdl Y.bdl P M (s.lossAt u.len)
      (s.solar.ticks (X*Y) (u.system.mul 0 z)) I f ∧
    ∀ e : u.Eval, Pays X.bdl Y.bdl P M (s.lossAt e.len)
      ((s.evalSolar e).ticks (X*Y) (e.system.mul 0 (y e))) I f := by
  have hr (e : u.Eval) : s.ReadPair e.len X.bdl Y.bdl :=
    Specialization.CanRead.pair (ReadKit.can_read _ (.eval e)) h.neutral hn X.dim_pos Y.dim_pos
  have he (e : u.Eval) := from_bank h hs hp hr hL hy hc hm e (y e) (hzero e) (hb e) hf
  have av := s.average_ticks ((u.sections.rel_zero X).mul hz)
  exact ⟨pays_total h hs hp hr (fun i => (av i).integrable) (fun i => (av i).integral_eq.symm)
    hf he, he⟩

end

open Mixed Meters Passive

variable [SensorAPI] [Digit.API] [GraphZeroAPI]

section

variable {B : Base} [B.R.Full] {T : PlaceTower}
    {N : Sky finiteKit B.R} {G : GLift N}
    {M : Sky.Screen B N (Physical.script T)}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {c : ℝ}
    {p : Nat.Primes} {K : GField} {m : ℕ} {t L : ℝ}
    {D E : ALab finiteKit} {A : K.G → D →+ E}

private lemma graph_zero_seat [G.Sound]
    (hv : M.Valid Set.univ Physical.rate 1)
    (hs : Safe ρ c p K m t L D E A)
    (X : Row B.R.B) (P : Profile K.G → X.bdl.Cut) {b}
    (e : (B.prime p).Eval) (J : FBand b) (i : K.G) (f) :
    e.canSun.ticks (X * G.row 1 (D.prod E).lab)
      (e.system.mul 0 (seatEval G M e ℓ m t D E))
      (piece X.bdl _ P J i f (plot G D E A i)) = 0 := by
  let := G.blue
  have h := (SensorAPI.ok _ (valid_model_eval hv e) hs.m_pos hs.T_pos (ℓ := ℓ)).caps hs.killD
  simp_rw [piece,IndepPair.wound,Sb.rect_eq_tensor]
  exact ticks_graph_zero G _ _ (G.fiber 1 e) D E (A i⁻¹) _ h.low X
    (fun x => P (stamp J i (f x))) id

variable [SlotLossAPI] [B.Regular] [B.R.Excess] [B.R.GroupingKit]
    [LMS.JTheory.{0}] [ReadKit]

private lemma payment {s : Spindle B.R}
    (hd : DiskLaw ρ c s G M)
    (ha : s.Valid B.pal Set.univ 1)
    (hg : G.Good)
    (hv : M.Valid Set.univ Physical.rate 1) :
    PaymentLaw ρ c s G M := by
  intro p K w hw hx m t D E
  let u := B.prime p
  let X := (s.X w).row hx
  let Y := G.row 1 (D.prod E).lab
  have hz : u.sections.Rel (seat G M p ℓ m t D E) (fun e => seatEval G M e ℓ m t D E) :=
    Filter.Eventually.of_forall fun e => rep_seat hv e ℓ m t D E G
  have hr : EN.HasRate N.gen 1 := hv.rate_eq
  have h {L A} (hs : Safe ρ c p K m t L D E A)
      {b} (I : FBand b) (hp : I.len ≤ logPrime p)
      {a f} (hf : Eligible (G := K.G) I w L a f) :=
    all_from_bank (X := X) (Y := Y) (M := plot G D E A)
      (((ha.holds hw.le).active (Set.mem_univ K)).lossSlots p)
      ⟨B.isLocallyConstant_sector _ _, fun e => B.p_sector ..⟩ hp hs.L_pos
      (G.neutral ..) (G.dim ..)
      (fun _ => mark_clear G _) (fun _ => mark_law G _ hr hs.nontrivial)
      hz (graph_zero_seat hv hs X _) (fun e => hd hs hw hx e I hp) hf
  constructor
  · intro L A hs b I hp a f hf
    exact (h hs I hp hf).1
  · intro _ e L A hs b I hp a f hf
    exact (h hs I hp hf).2 e

end

omit [HaveSun] in
theorem windPayAPI [DiskAPI] [SlotLossAPI] [ReadKit] [∀ R : Arith, R.Excess]
    [∀ R : Arith, R.GroupingKit] [LMS.JTheory.{0}] :
    WindPayAPI where
  windPay ρ hρ := by
    obtain ⟨c,hc,h⟩ := DiskAPI.disk ρ hρ
    refine ⟨c,hc,?_⟩
    intro _ _ _ _ _ _ d _ _ _ ha hd hg hv hj
    exact payment (fun hs => h (d := d) ⟨ha,hd,hg,hv,hj⟩ hs) ha hg hv

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
