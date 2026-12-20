module

public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Cap
public import OAI.NumberTheory.ShaFiniteness.Initial.Area.Path
public import OAI.NumberTheory.ShaFiniteness.Tape.Profile

/-!
# Equality of section profiles and containment in the HN cut
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Area

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology
variable {D : Script} {S : Square D} [TapeTheory]

namespace Trial
open Stage.Obj

variable (T : Trial S) {t u x : ℝ}

lemma solutions_final (ht : T.B.cost ≤ t) :
    len (T.solutions t) = t+T.rebate :=
  (S.tape.len_sol T.B ht).trans (add_comm ..)

lemma zeroes_start (ht : t ≤ T.mu) : len (T.zeroes t) = 0 := by
  have h := T.zeroes_le_ker t
  rw [Hom.ker_eq_bot.mpr (S.inj T.test ht)] at h
  rw [le_bot_iff.mp h, Cut.len_bot]

lemma zeroes_final (ht : T.B.cost ≤ t) :
    len (T.zeroes (t+T.mu)) = t+T.rebate := by
  have h : len ((S.ev T.test (t+T.mu)).map (T.solutions (t+T.mu))) +
      len (T.zeroes (t+T.mu)) = len (T.solutions (t+T.mu)) := Hom.rank ..
  have hp : 0 ≤ T.mu := T.test.val.width_pos.le
  rw [T.solutions_final (by linarith), ev_sol_top T.B T.test
      (by rw [add_comm t]; gcongr),
      show len (⊤ : (S.slot T.test).obj.Cut) = T.mu from S.slot_vol _] at h
  linarith

lemma solutions_book (ht : 0 ≤ t) :
    T.Book t x ↔ x ≤ len (T.solutions t) := by
  refine path_iff (b := fun s => len (T.solutions s)) T.close ?_ T.step ?_ ?_ ht
  · rw [S.zero_len_V le_rfl]
    exact T.start _
  · intro u v _ huv
    have h := S.tape.len_support T.sigma_module T.sigma_prefix v u
    have k : S.tape.span T.solutions v ≤ T.bank v := le_sup_left
    linarith only [h,mul_le_mul_of_nonneg_left (len_mono k) (sub_nonneg.mpr huv)]
  · filter_upwards [eventually_ge_atTop T.B.cost,T.cap] with s hs hc
    rw [T.solutions_final hs]
    exact hc

lemma zeroes_book (ht : 0 ≤ t) :
    T.Book t x ↔ x ≤ len (T.zeroes (t+T.mu)) := by
  refine path_iff (b := fun s => len (T.zeroes (s+T.mu))) T.close ?_ T.step ?_ ?_ ht
  · rw [zero_add,T.zeroes_start le_rfl]
    exact T.start _
  · intro u v _ huv
    have h := S.tape.len_support T.zeroes_module T.zeroes_prefix (v+T.mu) (u+T.mu)
    have k : S.tape.span T.zeroes (v+T.mu) ≤ T.bank v := le_sup_right
    linarith only [h,mul_le_mul_of_nonneg_left (len_mono k) (sub_nonneg.mpr huv)]
  · filter_upwards [eventually_ge_atTop T.B.cost,T.cap] with s hs hc
    rw [T.zeroes_final hs]
    exact hc

theorem translate (t) : len (T.zeroes (t+T.mu)) = len (T.solutions t) := by
  rcases le_total 0 t with h | h
  · apply le_antisymm
    · rw [← T.solutions_book h,T.zeroes_book h]
    · rw [← T.zeroes_book h,T.solutions_book h]
  · rw [T.zeroes_start (by linarith), S.zero_len_V h]

lemma slope (ht : 0 ≤ t) (hu : t ≤ u) :
    len (T.solutions t) + (u-t) * len (T.bank t) ≤ len (T.solutions u) := by
  rw [← T.solutions_book (ht.trans hu)]
  exact T.step ht ((T.solutions_book ht).mpr le_rfl) hu le_rfl

lemma len_bank_le (ht : 0 ≤ t) : len (T.bank t) ≤ len (S.tape.hn T.B t) := by
  refine ge_of_tendsto ((S.tape.span_tendsto T.B t).len) ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  have h := S.tape.len_support T.sigma_module T.sigma_prefix u t
  change len (T.bank t) ≤ len (S.tape.span T.solutions u)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  linarith only [h,T.slope ht hu.le]

/-- Taking a right limit upgrades our length bound to inclusion at
every time, even a jump: the ordinary spans already grow to HN on
the right and the second span cannot add length there. -/
lemma span_zeroes_le (ht : 0 ≤ t) :
    S.tape.span T.zeroes (t+T.mu) ≤ S.tape.hn T.B t := by
  rw [← sup_eq_left]
  symm
  apply eq_of_len_eq le_sup_left
  refine le_antisymm (len_mono le_sup_left) (ge_of_tendsto (S.tape.hn_right T.B t).len ?_)
  filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
  refine le_trans (len_mono (sup_le_sup ?_ ?_)) (T.len_bank_le (ht.trans hu.le))
  · exact (S.tape.opt_span T.B u).hn_le hu
  · exact S.tape.span_mono T.zeroes_module (by gcongr)

/-- Conversely, by secant inequalities, the second span has to
have length at least that of any strictly earlier HN. -/
lemma le_len_span_zeroes (hu : t < u) :
    len (S.tape.hn T.B t) ≤ len (S.tape.span T.zeroes (u+T.mu)) := by
  have opt := S.tape.opt_hn T.B t
  have h := S.tape.len_support T.zeroes_module T.zeroes_prefix (u+T.mu) (t+T.mu)
  rw [T.translate, T.translate] at h
  unfold solutions at h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  linarith only [h,opt.eq,S.tape.le_len_sol T.B opt.small u]

end Trial
end OAI.NumberTheory.ShaFiniteness.Area
