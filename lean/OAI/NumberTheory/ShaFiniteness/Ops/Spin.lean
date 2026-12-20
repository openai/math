module

public import OAI.NumberTheory.ShaFiniteness.Ops.Turn

/-!
# Sequences of turns

Choose a sequence turning at approximations to a given charge,
with each turn's bins divided into two groups. Their limiting
masses are positive. This will allow us to reconstruct gradings
with the splitting rule for the threshold `H`.

In the degenerate cases (`H` is all or nothing), both groups take
all bins and we simply halve the final weights.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops Filter Topology

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    (S : Model D) (e : ℕ ↪ ℕ) (p : Nat.Primes) {q : Nat.Primes}

structure Spin (Q : VPlace D.K q → S.State) (H : S.states) where
  t : ℕ → S.Turn e p q
  approx : Tendsto (fun n => (t n).Q) atTop (𝓝 Q)
  mesh : Tendsto (fun n => (t n).P.mesh) atTop (𝓝 0)
  m : Bool → ℝ
  pos (i) : 0 < m i
  sel (i : Bool) (n : ℕ) : Finset (t n).P.Index
  mass (i) : Tendsto (fun n => ∑ j ∈ sel i n, (t n).P.mass j ⊤) atTop (𝓝 (m i))
  factor : ℝ
  factor_pos : 0 < factor
  add (n : ℕ) (f : (t n).P.Index → ℝ) :
    factor * ∑ i, ∑ j ∈ sel i n, f j = ∑ j, f j
  split (a : S.states) :
    Tendsto (fun n => len H * ∑ j ∈ sel true n, (t n).P.mass j a)
      atTop (𝓝 (m true * len (H ⊓ a)))

variable {S e p} {Q : VPlace D.K q → S.State} {H : S.states}

private lemma mass_all (t : S.Turn e p q) : ∑ j, t.P.mass j ⊤ = 1 :=
  (t.P.sum_mass _).trans S.total_states

variable [PriceTheory]

private lemma tends_upper (t : ℕ → S.Turn e p q)
    (ha : Tendsto (fun n => (t n).Q) atTop (𝓝 Q))
    (hm : Tendsto (fun n => (t n).P.mesh) atTop (𝓝 0)) :
    Tendsto (fun n => (t n).P.upper) atTop (𝓝 (S.price Q)) := by
  have d (n) : dist (S.price (t n).Q) (t n).P.upper ≤ (t n).P.mesh := by
    simpa only [dist_comm (S.price _), S.rate_state, Real.sqrt_one, one_mul]
      using (t n).P.dist_upper
  exact (((S.continuous_price (t 0).active).tendsto Q).comp ha).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) d hm)

private lemma group (t : ℕ → S.Turn e p q)
    (ha : Tendsto (fun n => (t n).Q) atTop (𝓝 Q))
    (hm : Tendsto (fun n => (t n).P.mesh) atTop (𝓝 0))
    (r : ℝ) (h : H = cut (S.price Q) r) :
    Nonempty (S.Spin e p Q H) := by
  by_cases deg : H = ⊥ ∨ H = ⊤
  · refine ⟨⟨t, ha, hm, fun _ => 1, fun _ => one_pos, fun _ _ => Finset.univ,
      fun _ => by simp only [mass_all]; exact tendsto_const_nhds,
      1/2, by norm_num, fun n f => ?_, fun a => ?_⟩⟩
    · rw [Fintype.sum_bool]; ring
    · simp_rw [Paving.sum_mass]
      rcases deg with bot|top
      · simp [bot]
      · simp [top, S.total_states]
  obtain ⟨j,hj⟩ := Paving.exists_boundary (fun n => (t n).P) (tends_upper t ha hm) r
  let s n := (t n).P.tail (j n)
  have k (a : S.states) :
      Tendsto (fun n => ∑ i ∈ s n, (t n).P.mass i a) atTop (𝓝 (len (H ⊓ a))) := by
    rw [h, inf_comm]; simp only [s, Paving.mass_tail]
    exact (tendsto_const_nhds.inf_nhds hj).len
  refine ⟨⟨t, ha, hm, fun i => cond i (len H) (1 - len H), ?_,
    fun i n => cond i (s n) (s n)ᶜ, ?_, 1, one_pos,
    fun n f => ?_, fun a => (k a).const_mul (len H)⟩⟩
  · rintro (_|_)
    · exact sub_pos.mpr ((strictMono_len (lt_top_iff_ne_top.mpr (fun h => deg (.inr h)))).trans_eq
        S.total_states)
    · exact len_bot.symm.trans_lt (strictMono_len (bot_lt_iff_ne_bot.mpr (fun h => deg (.inl h))))
  · have top := k ⊤
    rw [inf_top_eq] at top
    rintro (_|_)
    · simp only [Bool.cond_false]
      refine (tendsto_const_nhds.sub top).congr (fun n => ?_)
      rw [sub_eq_iff_eq_add, add_comm, Finset.sum_add_sum_compl, mass_all]
    · exact top
  · rw [one_mul, Fintype.sum_bool, Bool.cond_true, Bool.cond_false, Finset.sum_add_sum_compl]

private lemma of_approx (hq : Unram D.K q)
    {x : ℕ → VPlace D.K q → S.State} (lim : Tendsto x atTop (𝓝 Q))
    (hs : ∀ n v, SimpleOn (S.silent e) (x n v))
    (hc : ∀ n, p = q → ∀ v, SimpleOn S.cheapLattice (x n v))
    (r : ℝ) :
    Nonempty (S.Spin e p Q (cut (S.price Q) r)) := by
  choose t a b using fun n =>
    S.exists_turn e p q hq (hs n) (hc n) (show 0 < 1 / ((n : ℝ) + 1) by positivity)
  exact group t (by simpa only [a]) (squeeze_zero (fun n => (t n).P.grid.mesh_nonneg) b
    tendsto_one_div_add_atTop_nhds_zero_nat) r rfl

variable (S e)

lemma spin_main (hp : Unram D.K p) (d : VPlace D.K p → Chamber)
    (hd : ∀ v, (d v).On (Set.range e)ᶜ) (r : ℝ) :
    Nonempty (S.Spin e p (S.meter.eval ∘ d) (cut (S.price (S.meter.eval ∘ d)) r)) := by
  have h n v := (S.meter.ch_eval (hd v)).level_round (Levels.approx n)
  exact of_approx hp (x := fun n v => (Levels.approx n).round (S.meter.eval (d v)))
    (tendsto_pi_nhds.mpr fun _ => Levels.tendsto_round_approx _)
    (fun n v => (h n v).mono (fun _ hu => S.silent_level e hu))
    (fun n _ v => (h n v).mono (fun _ hu => S.cheap_level hu)) r

lemma spin_auxiliary (hp : Unram D.K p) {M : Menu} {x : S.State}
    (hx : (S.site hp M).Term (Set.range e)ᶜ x) (r : ℝ) :
    Nonempty (S.Spin e p (q := D.otherPrime p) (fun _ => x)
      (cut ((S.site hp M).aux x) r)) := by
  have h := S.term_lives_silent e hp hx
  obtain ⟨y,hy,lim⟩ := mem_closure_iff_seq_limit.mp
    ((S.basis_silent e).mem_closure_simpleOn_iff.mpr h)
  exact of_approx (D.unram_otherPrime p) (x := fun n _ => y n)
    (tendsto_pi_nhds.mpr fun _ => lim) (fun n _ => hy n)
    (fun _ h => (D.otherPrime_ne p h.symm).elim) r

namespace Spin
variable {S e} (s : S.Spin e p Q H)
include s

omit [PriceTheory] in
lemma active : Unram D.K q := (s.t 0).active

lemma tends_price :
    Tendsto (fun n => S.price (s.t n).Q) atTop (𝓝 (S.price Q)) :=
  ((S.continuous_price s.active).tendsto _).comp s.approx

lemma upper :
    Tendsto (fun n => (s.t n).P.upper) atTop (𝓝 (S.price Q)) :=
  tends_upper s.t s.approx s.mesh

omit [PriceTheory]

def wt (i : Bool) : ℝ := s.factor * s.m i

lemma wt_pos (i) : 0 < s.wt i := mul_pos s.factor_pos (s.pos i)

lemma combine {l : Filter ℕ} {f : (n : ℕ) → (s.t n).P.Index → ℝ}
    {z : Bool → ℝ}
    (h : ∀ i, Tendsto (fun n => ∑ j ∈ s.sel i n, f n j) l (𝓝 (s.m i * z i))) :
    Tendsto (fun n => ∑ j, f n j) l (𝓝 (∑ i, s.wt i * z i)) := by
  simp_rw [wt, mul_assoc, ← Finset.mul_sum]
  exact ((tendsto_finsetSum _ (fun i _ => h i)).const_mul s.factor).congr (fun n => s.add n _)

lemma sum_one : ∑ i, s.wt i = 1 := by
  have l := s.combine (f := fun n i => (s.t n).P.mass i ⊤) (z := fun _ => 1)
    (l := atTop) (fun i => by rw [mul_one]; exact s.mass i)
  simp only [mass_all, mul_one] at l
  exact tendsto_nhds_unique l tendsto_const_nhds

end Spin
end OAI.NumberTheory.ShaFiniteness.Model
