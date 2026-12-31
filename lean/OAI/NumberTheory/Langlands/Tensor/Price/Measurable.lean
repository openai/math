module

public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Measurability of score and sheet cost

No price laws are needed, even on prices at which a box supremum
is unbounded and `score` takes a default value.
-/

namespace OAI.NumberTheory.Langlands.Tensor.Price

open Analysis.Langlands

variable {X K α : Type} [Field K]


open Filter Topology

private theorem margin {b d : WithBot ℝ} {n : ℕ} (hn : 0 < n)
    (hb : ⊥ < d) (h : d < b) : (n : WithBot ℝ) * d < n * b := by
  obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp hb.ne'
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (hb.trans h).ne'
  simp only [← WithBot.coe_natCast, ← WithBot.coe_mul, WithBot.coe_lt_coe]
  exact mul_lt_mul_of_pos_left (WithBot.coe_lt_coe.mp h) (Nat.cast_pos.mpr hn)

private theorem eventually_lt_eval_add {p : Price X K}
    [Finite α] {A : Format X α} {t : α → K} {c : WithBot ℝ} {s : ℝ}
    (h : c < p.eval A t + s) :
    ∀ᶠ q in 𝓝 p, c < q.eval A t + s := by
  have e (u : WithBot ℝ) : c < u + s ↔ c + ↑(-s) < u := by
    rw [← WithBot.add_lt_add_iff_right (WithBot.coe_ne_bot (α := ℝ) (a := -s)),
      add_assoc, ← WithBot.coe_add, add_neg_cancel, WithBot.coe_zero, add_zero]
  simp_rw [e] at h ⊢
  exact (continuous_eval A t).continuousAt.eventually (lt_mem_nhds h)

variable [Finite α] (A : Format X α) (t : α → K) (σ : α → ℝ)

private theorem closed_upper (c : WithBot ℝ) :
    IsClosed {p : Price X K | c ∈ upperBounds (p.boxRates A t σ)} := by
  rw [isClosed_iff_frequently]
  intro p hp b hb
  by_contra! h
  obtain ⟨ι, hf, hn, P, s, hP, hs, hw⟩ := hb
  obtain ⟨d, cd, db⟩ := exists_between h
  have dm := margin (Nat.card_pos (α := ι)) (bot_le.trans_lt cd) db
  obtain ⟨q, hq, w⟩ := (hp.and_eventually (eventually_lt_eval_add (dm.trans_le hw))).exists
  have hd : d ∈ q.boxRates A t σ := ⟨ι, hf, hn, P, s, hP, hs, w.le⟩
  exact cd.not_ge (hq hd)

private theorem measurable_bdd :
    MeasurableSet {p : Price X K | BddAbove (p.boxRates A t σ)} := by
  have e : {p : Price X K | BddAbove (p.boxRates A t σ)} =
      ⋃ n : ℕ, {p | (n : WithBot ℝ) ∈ upperBounds (p.boxRates A t σ)} := by
    ext p
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨c,hc⟩
      obtain ⟨n, hn⟩ : ∃ n : ℕ, c ≤ ↑n := by
        cases c with
        | bot => exact ⟨0, bot_le⟩
        | coe x =>
          obtain ⟨n,h⟩ := exists_nat_ge x
          exact ⟨n, by rw [← WithBot.coe_natCast]; exact WithBot.coe_le_coe.mpr h⟩
      exact ⟨n, fun _ hb => (hc hb).trans hn⟩
    · rintro ⟨n,hn⟩; exact ⟨n,hn⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (closed_upper A t σ n).measurableSet

public theorem measurable_wExtend_score :
    Measurable (fun p : Price X K => wExtend (p.score A t σ)) := by
  apply measurable_of_Iic
  intro c
  by_cases h : c = ⊤
  · subst c; simp
  obtain ⟨c,rfl⟩ := exists_wExtend h
  have e :
      (fun p : Price X K => wExtend (p.score A t σ)) ⁻¹' Set.Iic (wExtend c) =
        {p | BddAbove (p.boxRates A t σ)}ᶜ ∪
        {p | c ∈ upperBounds (p.boxRates A t σ)} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, wExtend_le, Set.mem_union, Set.mem_compl_iff,
      Set.mem_ofPred_eq, score]
    by_cases hb : BddAbove (p.boxRates A t σ)
    · rw [csSup_le_iff' hb]
      exact ⟨fun g => .inr fun x hx => g x hx,
        fun g _ hx => (g.resolve_left (not_not.mpr hb)) hx⟩
    · rw [WithBot.sSup_of_not_bddAbove hb]
      exact iff_of_true bot_le (.inl hb)
  rw [e]
  exact (measurable_bdd ..).compl.union (closed_upper ..).measurableSet

public theorem measurable_total {β} [Countable β] (s : SFormat X β) (v : β → K) :
    Measurable (fun p : Price X K => p.total s v) :=
  Measurable.iSup fun _ => Measurable.iSup fun _ => measurable_wExtend_score ..

public theorem measurable_cost (x : Sheet X K) :
    Measurable (fun p : Price X K => p.cost x) :=
  measurable_total ..

end OAI.NumberTheory.Langlands.Tensor.Price
