module

public import OAI.NumberTheory.Langlands.Price.Regular
public import OAI.NumberTheory.Langlands.Price.HalfComplete

/-!
# Direct completeness suffices for regularity

Separate from `Regular` (high fanout); repeats its argument.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open Filter Topology CategoryTheory Limits

variable {C : TriCat.{0}} {P : Price C}

lemma DirectComplete.regular (h : P.DirectComplete) : P.Regular := by
  intro X p
  obtain ⟨u,anti,gt,t⟩ := exists_seq_strictAnti_tendsto p
  let x n := P.piece p (u n) X
  have high (n) : P.High p (x n) :=
    (P.cut (u n) _).high_B (P.upper_high p X)
  have low (n) : P.Low (u n) (x n) := (P.cut (u n) _).low
  have step (n) : ∃ f : x n ⟶ x (n+1), P.cost f ≤ P.mass (x n) - P.mass (x (n+1)) := by
    have k := P.cut_piece (gt (n+1)).le (anti (Nat.lt_succ_self n)).le X
    obtain ⟨_,f,j⟩ := k.ext
    refine ⟨f, ?_⟩
    unfold x
    rw [P.cost_eq' j, P.mass_split k, add_sub_cancel_right]
  choose f hf using step
  have summit : P.DirectSummit x f :=
    ⟨⟨p, u 0, fun n => ⟨high n, P.low_mono (low n) (anti.antitone (Nat.zero_le n))⟩⟩,
      summable_of_nonneg_le_diff (fun _ => P.cost_nonneg _) (fun n => P.mass_nonneg (x n)) hf⟩
  obtain ⟨Y,g,_,tg⟩ := h summit
  have a := high_direct tg (.of_forall high)
  have conv := converges_direct tg
  have b : P.Low p Y := conv.low' (fun q pq => (t.eventually (gt_mem_nhds pq)).mono
    (fun n hn => P.low_mono (low n) hn.le))
  have z := (IsZero.iff_id_eq_zero Y).mpr (P.orth a b _)
  have m := conv.mass
  rw [P.mass_of_isZero z] at m
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε pos
  obtain ⟨n,hn⟩ := (m.eventually (gt_mem_nhds pos)).exists
  filter_upwards [Ico_mem_nhdsGE (gt n)] with q hq
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (P.monotone_mass_lower X hq.1))]
  refine lt_of_le_of_lt ?_ hn
  rw [show x n = P.piece p (u n) X by rfl, P.mass_piece (gt n).le]
  exact sub_le_sub (P.monotone_mass_lower X hq.2.le) le_rfl

end OAI.NumberTheory.Langlands.Price
