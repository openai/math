module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Halo.Answer
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.PageProof
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Louden
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Docket
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge

/-! Changing the prices in an answer by selector agreement. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Outskirt

open WhFull Halo FairCut Impeller
open PIT FullTest Supply Filter
open scoped Ac

variable {I : Type}

section Amp
variable {M : Machine I} {p : Lamps M}
variable (E : Battery M) {U : UFrame I} {X Y : ∀ i, (p i).C}
  {L N H : ∀ i, Sb (X i)}

private theorem chainTiny
    (h : Tiny U p E (fun i => (L i).defect (N i)))
    (k : Tiny U p E (fun i => (N i).defect (H i))) :
    Tiny U p E (fun i => (L i).defect (H i)) := by
  have t := Tendsto.add h k
  rw [add_zero] at t
  refine squeeze_zero ?_ ?_ t
  · exact fun i => div_nonneg ((p i).ν_nonneg _) ((M.bench i).rank_nonneg _)
  intro i
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((p i).gap_triangle ..) ((M.bench i).rank_nonneg _)

private theorem chain (h : Coincide U p E L N) (k : Coincide U p E N H) :
    Coincide U p E L H :=
  ⟨chainTiny E h.1 k.1, chainTiny E k.2 h.2⟩

private theorem sendTiny (f : ∀ i, Mor (X i) (Y i))
    (h : Tiny U p E (fun i => (L i).defect (N i))) :
    Tiny U p E (fun i => ((f i).push (L i)).defect ((f i).push (N i))) :=
  squeeze_zero (fun i => div_nonneg ((p i).ν_nonneg _) ((M.bench i).rank_nonneg _))
    (fun i => div_le_div_of_nonneg_right ((p i).gap_push ..) ((M.bench i).rank_nonneg _)) h

private theorem send (f : ∀ i, Mor (X i) (Y i)) (h : Coincide U p E L N) :
    Coincide U p E (fun i => (f i).push (L i)) (fun i => (f i).push (N i)) :=
  ⟨sendTiny E f h.1, sendTiny E f h.2⟩

variable {s : Station I} {a : Batch M.N} {P R : Plate p}

private theorem tiny
    (hp : ∀ i, (p i).Full)
    (t : Subtle s p (P.claim (pence a)) (R.claim (pence a)))
    (al : ∀ᶠ i in s.U.f, (amp E a).Aligned i)
    (pos : ∀ᶠ i in s.U.f, 0 < levelOf E i) :
    Tiny s.U p E (fun i => (plan p (amp E a) i P).defect (plan p (amp E a) i R)) := by
  refine Tendsto.congr' ?_ t
  filter_upwards [al, pos] with i ali hi
  rw [eq_div_iff hi.ne', ← defect_turn E (hp i), turn_claim E (hp i), turn_claim E (hp i)]
  rw [show current E (pence a) = pence _ from rfl, ← in_push hp ali, ← in_push hp ali]
  exact (p i).gap_push_monic (payin_iso hp ali).monic _ _

end Amp

open Emission Oriel

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {m : T.Records} {q : Batch (x.machine m).N}

public theorem answers_trial
    {F : Face} {h : Ok U m q}
    {P R : Plate (x.lamp m)} {wage : Sb (vault U m h)}
    {a : Batch (x.machine m).N} {g : I → Marker} {y : Col → ℝ}
    (full : ∀ i, (x.lamp m i).Full)
    (bal : ∀ i, (x.lamp m i).Balanced)
    (wa : Twinkle (m.station U F) y g a)
    (hp : Answers F h P a wage)
    (t : Trial (m.station U F) g a P R) :
    Answers F h R a wage where
  honors f n := by
    have u := hp.honors f n
    refine ⟨u.ok, u.iso, ?_⟩
    have eq : deposit P u.ok = deposit R u.ok :=
      (sub_eq (m.station U F) bal _ _ _).mpr (plan_agree full wa t)
    rw [← eq, u.intact]
  ratifies E f n := by
    have u := hp.ratifies E f n
    have al := align wa
    have k := pence_agree full wa t
    exact ⟨u.harmless, fun _ b => chain _
      (send _ _ ⟨tiny E full k.1 al n.1, tiny E full k.2 al n.1⟩)
      (u.intact _ b)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Outskirt
