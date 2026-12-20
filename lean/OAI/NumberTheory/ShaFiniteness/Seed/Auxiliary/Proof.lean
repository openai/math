module

public import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary
import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary.Local
import OAI.NumberTheory.ShaFiniteness.Section.Small
import OAI.NumberTheory.ShaFiniteness.Section.Height
import OAI.NumberTheory.ShaFiniteness.Section.Discriminant

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


open Real Module

namespace Seed.Aux

variable {E : Geo} {T : Twist E} {m : ℕ} {H H' : ℝ}

private lemma patch [NeZero m] (hk : T.Killed m) (hs : SmallSpan T m H)
    (S : Finset Nat.Primes) (n : ℕ)
    (ht : ∀ (q) (e : Pad q), ∃ t, Target T m e n t)
    (hb : 2 * log m + (adelicCost (⊥ : Amb) + n * ∑ q ∈ S, log q.val) + H ≤ H') :
    ∃ f, SmallS T m H' f ∧ ∀ q ∈ S, ∀ e : Pad q, LocalSplit T m e f := by
  choose t ht using ht
  obtain ⟨f,hf,hcov,ha,hrest,hinf⟩ := section_target T.twist (Sects E m 1) ⊥ _ hs
    (fun _ h => h.cov) S (fun _ => n) t
    (fun q _ e _ => ⟨(ht q e).1, by simpa using (ht q e).2.1⟩)
  have pos (w P) : 0 ≤ green E w (m • P) ^ 1 := pow_nonneg (green_pos ..).le _
  have hloc (q) (hq : q ∈ S) (e : Pad q) : LocalSplit T m e f := by
    obtain ⟨d,hd,g,-,hg⟩ := toRep ⊥ e
    exact LocalSplit.transport hk hcov hg ((ht q d).2.2 f hf hcov (fun P =>
      (ha q hq d hd P (pos (.fin d) P) zero_le_one (fun _ h => h.fin d P)).trans_eq (mul_one _)))
  refine ⟨f,⟨hf,hcov,?_⟩,hloc⟩
  intro w P
  cases w with
  | inf g =>
    refine (hinf g P (pos (.inf g) P) (exp_pos H).le (fun _ h => h.arch g P)).trans ?_
    rw [finrank_Sects E m 1 (by have := Nat.pos_of_neZero m; positivity),mul_one,Nat.cast_pow,
      log_pow,← Finset.mul_sum,← exp_add,exp_le_exp]
    exact_mod_cast hb
  | @fin q e =>
    refine le_trans ?_ exp_zero.ge
    by_cases hq : q ∈ S
    · exact (hloc q hq e).1 P
    · exact hrest q hq e P (pos _ _) zero_le_one (fun _ h => h.fin e P)

private lemma small_root [NeZero m] {f} (hf : SmallS T m H f)
    {p} {e : Pad p} (hs : LocalSplit T m e f) :
    ∃ P ∈ Algebraic E, f P = 0 ∧ (T.orbit ⊥ P).ncard ≤ m ^ 2 ∧
      (m : ℝ) ^ 2 * height E P ≤ H := by
  obtain ⟨ι,_,R,hR⟩ := hs.2.1
  have hc : Fintype.card ι = m ^ 2 := hR.card.trans (mul_one _)
  have : Nonempty ι := Fintype.card_pos_iff.mp (hc.symm ▸ pow_pos (Nat.pos_of_neZero m) _)
  have hsum : ∑ i, (m : ℝ) ^ 2 * height E (R i) ≤ ∑ _i : ι, H := by
    rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hc,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left
      ((hR.sum_height_le hf.cov.untwist (.winf H) hf.fee).trans_eq (asum_winf H)) (sq_nonneg _)
  obtain ⟨i,-,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  refine ⟨R i,hR.algebraic hf.cov.untwist i,hR.zero i,?_,hi⟩
  rw [← hc,← Nat.card_eq_fintype_card,← Set.ncard_range_of_injective hR.inj]
  refine Set.ncard_le_ncard ?_ (Set.finite_range R)
  rintro _ ⟨⟨g,hg⟩,rfl⟩
  exact (hR.eq_zero (T.twist g (R i))).mp (by rw [hf.cov g hg,hR.zero,map_zero])

private lemma cost_bound {P : Pt} (hP : P ∈ Algebraic E)
    [NumberField (T.field ⊥ P)]
    (u : Param) (hb : adelicCost (⊥ : Amb) ≤ u.P)
    (hs : SmallSpan T m (u.P ^ 212))
    (hm : 2 ≤ m) (hlog : log m ≤ u.P ^ 103)
    (hc : (T.orbit ⊥ P).ncard ≤ m ^ 2)
    (hd : finrank ℚ (T.field ⊥ P) ≤ m ^ 2)
    (hh : (m : ℝ) ^ 2 * height E P ≤ u.P ^ 214) :
    adelicCost (T.field ⊥ P) ≤ u.P ^ 220 := by
  have hr := section_discr T ⊥ P hP id Function.injective_id hP hs
    (by nlinarith only [hm]) (by rwa [mul_one])
    (fun _ h g hg => h.cov g hg P) (fun _ h w => h.fee w P)
  rw [id_eq,Nat.cast_one,mul_one] at hr
  unfold adelicCost
  have hpos : 0 < finrank ℚ (T.field ⊥ P) := finrank_pos
  have hk : log (finrank ℚ (T.field ⊥ P)) ≤ u.P ^ 104 := by money only [hm,hlog,hd,hpos]
  have hr' : rdLog (T.field ⊥ P) ≤ u.P ^ 216 := by
    refine hr.trans ?_
    grw [hb,hk,hh]
    linarith only [show 1 ≤ u.P by money only,
      show u.P ≤ u.P ^ 104 by money only, show u.P ^ 104 ≤ u.P ^ 212 by money only,
      show u.P ^ 212 ≤ u.P ^ 214 by money only, show 100 * u.P ^ 214 ≤ u.P ^ 216 by money only]
  money only [hk,hpos,hr']

private lemma log_le_cost (L : Amb) [NumberField L] :
    log (finrank ℚ L) ≤ adelicCost L := by
  unfold adelicCost
  nlinarith only [rdLog_nonneg L, sq_nonneg (log (finrank ℚ L) + 1/2),
    sq_nonneg (log (finrank ℚ L) + 1)]

end Seed.Aux

namespace Seed

open Aux

theorem auxiliary : Auxiliary := by
  intro E S _
  obtain ⟨C,hspan⟩ := smallSpan_of_split_field E
  have big (c : ℝ) : ∀ᶠ u in large, c ≤ u.P :=
    Param.tendsto_P.eventually (eventually_ge_atTop _)
  filter_upwards [targets E, big C, big (adelicCost (⊥ : Amb)), big (∑ q ∈ S, log q.val)] with
    u ht hC hb hS p m T h
  rintro ⟨L,_,hL,hgrid,hcost⟩
  have hm : 2 ≤ m := p.prop.two_le.trans h.ple
  have : NeZero m := ⟨by omega⟩
  have hs : SmallSpan T m (u.P ^ 212) := by
    apply hspan T m h.killed L hL hgrid
    grw [log_le_cost,hcost,hC,h.logM]
    money (budget := 500000) only
  obtain ⟨f,hf,hloc⟩ := patch (H' := u.P ^ 214) h.killed hs (insert p S) (prec u)
    (ht T m hm h.killed h.logM) (by
      rw [Finset.sum_insert h.clean]
      grw [h.logM,hb,h.high,hS]
      unfold prec
      money (budget := 500000) only)
  obtain ⟨P,hP,hfP,hc,hh⟩ := small_root hf (hloc p (Finset.mem_insert_self ..) Classical.ofNonempty)
  have hd : finrank ℚ (T.field ⊥ P) ≤ m ^ 2 := by
    rwa [T.finrank_field ⊥ hP, IntermediateField.finrank_bot, mul_one]
  have := T.numberField_field ⊥ hP
  refine ⟨T.field ⊥ P,inferInstance,P,T.defined_field ⊥ hP,hP,?_,hd,
    cost_bound hP u hb hs hm h.logM hc hd hh,fun q hq e => ?_⟩
  · money only [p.prop.pos,h.low,h.ple,hh]
  · obtain ⟨j,hj⟩ := (hloc q hq e).2.2
    exact ⟨j, fun g hg hfix =>
      (T.fixes_field_iff hP).mpr ⟨fixes_bot g,hj g hg hfix P hfP⟩⟩

end Seed

end OAI.NumberTheory.ShaFiniteness
