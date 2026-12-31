module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Brill
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Rung
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Filing broad BP prices

Adaptation of `../../EyeYear/File` to sparks. Credentials and comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT FullTest Supply Filter

open EyeYear
open scoped Ac Topology

section Annual
variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {a : Batch M.N} {x : Qty} {y : Col → ℝ} {m : I → Marker}
variable {z : ∀ i, FeeSample M i}

theorem issues :
    Aboard s p → Spark s x y m a → ∃ r : Receipts M a, Receipts.Valid s.U r :=
  fun k h => ⟨_, forms h.toTwinkle k.wealth⟩

theorem branch (g : Aboard s p) (h : FeePoll s x z) : ValidBranch s p x z := by
  have c := h.auth.credit h.mark.allowed h.spare
  have v := g.vacant c.allowed ((Approaches.const s.F.supports_zero).congr
    (c.zero.mono fun _ e => e.symm)) c.mint
  have ord := h.root g.toAdjusted
  exact ⟨h, ord, v, v.mark ord.toMark (h.auth.fits h.mark) h.auth.join⟩

variable {r : Receipts M a}

theorem cleared (g : Aboard s p) (h : Spark s x y m a) (v : Receipts.Valid s.U r) :
    Cleared s p x y m r := by
  have aligned := align h.toTwinkle
  have cost := budget h.toTwinkle
  have k z (e : Picks s.U (falls m r) z) := branch g ((h.roll g.toAdjusted).feePoll v e)
  refine ⟨h, v, aligned, k _, ?_, ?_, ?_, aligned.mono fun i d => claim r i g.full d⟩
  · intro z e
    have src := h.sift g.toAdjusted e
    obtain ⟨ord, sp⟩ := (k z e).auth.root g.toAdjusted src.toMark src.spare
    refine ⟨ord.toMark, sp, src.limit.congr' ?_⟩
    filter_upwards [(k z e).auth] with i d
    funext c
    simp only [Tokens.widthR, d.principal.width]
  · refine cost.thin g.full (fun i j => (fee r i p j).ker.obj) _
      (aligned.mono fun i d => (carries r i g.full d).ker.obj_iso) ?_
    exact Minute.select (falls m r)
      (fun _ z => z.charge s p (z.arrow p).ker.obj)
      fun _ e => (k _ e).fee_damage.1
  · refine cost.thin g.full (fun i j => (fee r i p j).range.quot) _
      (aligned.mono fun i d => (carries r i g.full d).range.quot_iso) ?_
    exact Minute.select (falls m r)
      (fun _ z => z.charge s p (z.arrow p).range.quot)
      fun _ e => (k _ e).fee_damage.2

theorem plates (h : Twinkle s y m a) (hp : ∀ i, (p i).Full)
    {P Q : Plate p} (t : Tally s (flag a m) r P Q) :
    Subtle s p (fun i => paper p r i P) (fun i => paper p r i Q) := by
  let damage i (z : FeeSample M i) := (P.cut i z.r.root).defect (Q.cut i z.r.root)
  exact (budget h).thin hp (fun i j => damage i (falls m r i j)) _
    (.of_forall fun i => (paid r i hp P).defect_iso (paid r i hp Q))
    (Minute.select (falls m r) (fun i z => z.charge s p (damage i z)) t)

variable [Serre.Available.{0}]

abbrev shadow (s : Station I) (p : Lamps M) := s.U.ranked (fun i => (p i).C)

theorem sub_le (s : Station I) (hp : ∀ i, (p i).Balanced)
    (X : (shadow s p).cat) (L H : ∀ i, Sb (X.rep i)) :
    (shadow s p).sub X L ≤ (shadow s p).sub X H ↔ Subtle s p L H := by
  have key i : ((shadow s p).weight i).eGap (L i) (H i) =
      ENNReal.ofReal ((p i).ν ((L i).defect (H i))) := by
    rw [bill_len (hp i), Length.eGap, Length.rk, Mor.range_seq, Sb.range_incl]
    rfl
  rw [ULPlan.sub_le_iff]
  simp_rw [key]
  constructor
  · intro h
    have z := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [ENNReal.toReal_zero, Function.comp_def,
      ENNReal.toReal_ofReal (Lamp.ν_nonneg ..)] at z
    exact z
  · intro h
    have z := ENNReal.tendsto_ofReal h
    rwa [ENNReal.ofReal_zero] at z

theorem sub_eq (s : Station I) (hp : ∀ i, (p i).Balanced)
    (X : (shadow s p).cat) (L H : ∀ i, Sb (X.rep i)) :
    (shadow s p).sub X L = (shadow s p).sub X H ↔ Subtle s p L H ∧ Subtle s p H L :=
  le_antisymm_iff.trans (and_congr (sub_le s hp ..) (sub_le s hp ..))

theorem climb (s : Station I) (hp : ∀ i, (p i).Balanced)
    {X Y : ∀ i, (p i).C} (f : ∀ i, Mor (X i) (Y i))
    (h : (shadow s p).ok Y)
    (loss : Thin s p (fun i => (f i).ker.obj))
    (missing : Thin s p (fun i => (f i).range.quot)) :
    ∃ k, ((shadow s p).map ((shadow s p).obj _ k) ((shadow s p).obj _ h) f).IsIso :=
  rung s.U _ f h
    (Tendsto.congr (fun i => bill_len (hp i) _) loss)
    (Tendsto.congr (fun i => bill_len (hp i) _) missing)

end Annual

open Emission Oriel

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
    {d : ℚ} {w : Qty} {y : Col → ℝ} {g : I → Marker}
    {q : Batch (x.machine m).N} {r : Receipts (x.machine m) q}

theorem docket :
    let t := {m.station U F with pad := d}
    Aboard t (x.lamp m) → (∀ i, (x.lamp m i).Balanced) →
    Spark t w y g q → Receipts.Valid U r →
    Ok U m q → Docket U F d w y g r := by
  intro t a hp h v ok
  have b := cleared a h v
  obtain ⟨k, iso⟩ := climb t hp (bridge (x.lamp m) r) ok b.loss b.missing
  change (step x U).ok (purse (x.lamp m) r) at k
  have intact P : (ferry r ok k).push (book r k P) = price P r ok := by
    rw [book, ferry, price, ← ULPlan.sub_push]
    exact (step x U).sub_congr_ae _ (b.claim.mono fun _ e => e P)
  have smaller {P Q} (e : Tally t (flag q g) r P Q) : book r k P ≤ book r k Q :=
    (sub_le t hp ((step x U).obj _ k) _ _).mpr (plates h.toTwinkle a.full e)
  have le {P Q} (e : Tally t (flag q g) r P Q) : price P r ok ≤ price Q r ok := by
    rw [← intact, ← intact]
    exact Mor.push_mono _ (smaller e)
  exact ⟨b, ok, k, iso, intact, smaller, le, fun z => le_antisymm (le z.1) (le z.2)⟩

theorem same {P Q} :
    let t := {m.station U F with pad := d}
    Aboard t (x.lamp m) → (∀ i, (x.lamp m i).Balanced) →
    Spark t w y g q → Receipts.Valid U r →
    Gleam t w y g P Q → ∀ h : Ok U m q, price P r h = price Q r h := by
  intro t a hp h v L ok
  exact (sub_eq t hp (vault U m ok) (P.claim r) (Q.claim r)).mpr
    (through a.toAdjusted a.full L h v)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
