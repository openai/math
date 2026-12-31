module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Base
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Currency conversion

The `Thin` and `Subtle` senses for a unit gauge correspond exactly to
null lengths and inclusions respectively in the price vault.
Here just the forward directions; cf. also `Oriel.step_subtle` and
`Shuttle.FareNeutral`, but avoiding higher-level dependencies.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

open Filter
open scoped Topology

variable {S S' : RollSheet P} (u : Ticket P S) (v : Ticket P S')
  (f : MX P.M S.box S'.box)

private lemma exchange :
    u.bridge.inv ≫ (P.bill.reader.map S S' f).cat ≫ v.bridge.hom =
      ((step P).map u.vault v.vault (P.v.map f)).cat := by
  rw [Iso.inv_comp_eq]
  exact (step P).totalMap_hom _ _ u.ok v.ok _

omit [Serre.Available] in
private lemma actual {B : Bench} {l : Lamp B} (b : l.Balanced) (X : l.C) :
    l.ν X = len l.C X := by
  have d : l.deep X = ⊥ := by simp [Lamp.deep,b.dark]
  rw [Lamp.ν,b.factor,d,one_mul]
  simpa using (len _).sb_add_quot (⊥ : Sb X)

variable (h : P.Valid)
include h

omit [Serre.Available] in
private lemma null {X} (t : Thin (station P) P.v.lamp X) :
    Tendsto (fun i => (step P).weight i (X i)) P.U.f (𝓝 0) := by
  obtain ⟨_,_,_,a⟩ := h
  have z := ENNReal.tendsto_ofReal
    ((tendsto_congr (fun i => actual (a.lamp i) _)).mp t)
  rw [ENNReal.ofReal_zero] at z
  exact z

lemma Ticket.coin {X Y : ∀ i, Sb (P.v.obj S.box i)}
    (t : Subtle (station P) P.v.lamp X Y) :
    (step P).sub u.vault X ≤ (step P).sub u.vault Y := by
  rw [ULPlan.sub_le_iff]
  refine (tendsto_congr ?_).mp (null h t)
  intro i
  rw [Length.eGap,Length.rk,Mor.range_seq,Sb.range_incl]
  rfl

include u v in
lemma Ticket.convert (t : (f.tape P.v.mask).Neutral (station P) P.v.lamp) :
    IsIso ((P.bill.reader.map S S' f).cat) := by
  have e : ((step P).map u.vault v.vault (P.v.map f)).IsIso := by
    rw [Mor.isIso_iff,Mor.monic_iff_ker,Mor.epic_iff_range,
      ← ULPlan.sub_ker, ← ULPlan.sub_range, ← le_bot_iff, ← top_le_iff,
      ← (step P).sub_bot u.vault, ← (step P).sub_top v.vault,
      ULPlan.sub_le_iff, ULPlan.sub_le_iff]
    simp only [Length.eGap_bot, Length.eGap_top_left]
    exact ⟨null h t.1,null h t.2⟩
  have g := exchange u v f
  rw [Iso.inv_comp_eq,← Iso.eq_comp_inv] at g
  rw [g]
  have : IsIso ((step P).map u.vault v.vault (P.v.map f)).cat := ⟨e⟩
  infer_instance


lemma Ticket.loyal {i : deposit P S ≅ deposit P S'} {Q}
    (k : (P.bill.reader.map S S' f).cat = i.hom)
    (g : (f.tape P.v.mask).Sends (station P) Q Q)
    (l : (f.tape P.v.mask).Fills (station P) Q Q) :
    Loyal P S S' i Q u v := by
  rw [Loyal,← k,exchange]
  change Mor.push ((step P).map _ _ _) ((step P).sub u.vault _) = _
  rw [← ULPlan.sub_push]
  exact le_antisymm
    (v.coin h (g _ _ u.valid v.valid))
    (v.coin h (l _ _ u.valid v.valid))

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
