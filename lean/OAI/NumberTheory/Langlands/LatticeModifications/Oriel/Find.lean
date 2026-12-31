module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Carve
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! # Plate reckonings in a step -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe Filter

open Supply PIT Emission XP
open scoped Ac


open scoped Topology

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {U : UFrame I} {F : Face} {m : T.Records}

variable (F) {p : Batch (x.machine m).N} (h : Ok U m p)
  (bal : ∀ i, (x.lamp m i).Balanced)


abbrev crumb (P : Paint x m) (r : Receipts (x.machine m) p) : Sb (vault U m h) :=
  (step x U).sub _ (P.claim r)

omit [Serre.Available] in
private lemma cost_len {B : Bench} {l : Lamp B} (b : l.Balanced) (X) :
    l.ν X = len l.C X := by
  have d : l.deep X = ⊥ := by simp [Lamp.deep,b.dark]
  rw [Lamp.ν,b.factor,d,one_mul]
  simpa using (len _).sb_add_quot (⊥ : Sb X)

include bal

lemma step_subtle {S T : ∀ i, Sb ((x.viewer m).obj p i)}
    (s : Subtle (m.station U F) (x.lamp m) S T) :
    (step x U).sub (vault U m h) S ≤ (step x U).sub (vault U m h) T := by
  have r : Tendsto (fun i => len _ ((S i).defect (T i))) U.f (𝓝 0) :=
    tendsto_congr (fun i => cost_len (bal i) _) |>.mp s
  have t := ENNReal.tendsto_ofReal r
  rw [ENNReal.ofReal_zero] at t
  refine ((step x U).sub_le_iff ..).mpr ((tendsto_congr ?_).mp t)
  intro i
  rw [Length.eGap,Length.rk,Mor.range_seq,Sb.range_incl]
  rfl


variable {F}

structure RatesHere (F : Face) (w : Qty) {E : (step x U).cat}
    (val : Paint x m → Sb E) : Prop where
  le {P Q} : OrdLE (m.station U F) w P Q → val P ≤ val Q
  top : val ⊤ = ⊤
  inf (P Q) : val (P ⊓ Q) = val P ⊓ val Q
  sup (P Q) : val (P ⊔ Q) = val P ⊔ val Q

private lemma step_both {S T : ∀ i, Sb ((x.viewer m).obj p i)}
    (s : Both (m.station U F) (p := x.lamp m) S T) :
    (step x U).sub (vault U m h) S = (step x U).sub (vault U m h) T :=
  le_antisymm (step_subtle _ _ bal s.1) (step_subtle _ _ bal s.2)

lemma crumb_rates {w} {r : Receipts (x.machine m) p}
    (e : Reckoning (m.station U F) (x.lamp m) w r) :
    RatesHere F w (fun P => crumb h P r) where
  le a := step_subtle _ _ bal (e.order a)
  top := (step_both _ bal e.top).trans ((step x U).sub_top _)
  inf P Q := (step_both _ bal (e.min P Q)).trans ((step x U).sub_inf ..)
  sup P Q := (step_both _ bal (e.max P Q)).trans ((step x U).sub_sup ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
