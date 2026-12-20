module

public import OAI.NumberTheory.ShaFiniteness.Ops.Silent
public import OAI.NumberTheory.ShaFiniteness.Ops.Clamp
public import OAI.NumberTheory.ShaFiniteness.Ops.Pavetail

/-!
# Turning by a simple charge

A finite approximation to the grading operation in a twist. One
supply of addresses is reserved to survive the turn. `p` is the main
prime; `q` is the prime we turn at, possibly equal (then we require the
charge to have cheap levels).

Our bins are exactly between optimizers, with interval degrees `score`
nonpositive. We give degree estimates both on fixed nice test cuts
(`le_sum_score`) and on survivor levels (`score_level`). The second
charging estimates come in the next file.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Ops

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
  (S : Model D) (e : ℕ ↪ ℕ) (p q : Nat.Primes)

structure Turn where
  active : Unram D.K q
  Q : VPlace D.K q → S.State
  silent : ∀ v, SimpleOn (S.silent e) (Q v)
  cheap : p = q → ∀ v, SimpleOn S.cheapLattice (Q v)
  g : Levels
  supports : ∀ v, g.Supports (Q v)
  P : Paving (S.price Q)
  ends : P.grid.hi = g.hi

lemma exists_turn [PriceTheory] (hq : Unram D.K q) {Q : VPlace D.K q → S.State}
    (hs : ∀ v : VPlace D.K q, SimpleOn (S.silent e) (Q v))
    (hc : p = q → ∀ v, SimpleOn S.cheapLattice (Q v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : S.Turn e p q, T.Q = Q ∧ T.P.mesh ≤ ε := by
  obtain ⟨f,hf⟩ := exists_common_levels (fun v => (hs v).simple)
  obtain ⟨g,h⟩ := Levels.exists_range ((Set.finite_range f).insert (f.hi + 1))
    (Set.insert_nonempty ..)
  have hg v := (hf v).mono (g' := g) (by rw [h]; exact Set.subset_insert ..)
  obtain ⟨i,hi⟩ : f.hi + 1 ∈ Set.range g := by rw [h]; exact Set.mem_insert ..
  have lt : f.hi < g.hi := (lt_add_one _).trans_le (hi ▸ g.le_hi i)
  have a : cut (S.price Q) g.lo = ⊤ :=
    Subtype.ext ((S.cut_price' hq hg _).trans (S.tape.hn_top (S.cost_charges g Q).le))
  have b : cut (S.price Q) g.hi = ⊥ :=
    Subtype.ext ((S.cut_price' hq hf _).trans (S.tape.hn_bot _ (sub_neg.mpr lt)))
  obtain ⟨P,-,ends,hP⟩ := Paving.exists_fine g.lo_le_hi a b hε
  exact ⟨⟨hq,Q,hs,hc,g,hg,P,ends⟩,rfl,hP⟩

namespace Turn

variable {S e p q} (T : S.Turn e p q)

abbrev hist := S.charges T.g T.Q

def delay (i : T.P.Index) := T.g.hi - T.P.right i

lemma delay_nonneg (i) : 0 ≤ T.delay i :=
  sub_nonneg.mpr ((T.P.grid.le_hi _).trans_eq T.ends)

abbrev chain (j : T.P.Edge) : S.states := T.P.chain j
abbrev lo (i : T.P.Index) : S.states := T.P.lo i
abbrev hi (i : T.P.Index) : S.states := T.P.hi i
abbrev gr (i : T.P.Index) (W : S.states) : S.states := T.P.gr i W

/-- Interval degree after further history. -/
def score (i : T.P.Index) (H : S.tape.Hist) (X : S.states) : ℝ :=
  S.tape.deg (H ++ T.hist) X - S.tape.deg (H ++ T.hist) (T.lo i) +
    T.delay i * (len X - len (T.lo i))

lemma score_lo (i H) : T.score i H (T.lo i) = 0 := by simp [score]

lemma score_le (i H) {X} (h : T.lo i ≤ X) :
    T.score i H X ≤ T.score i [] X :=
  add_le_add (S.tape.rel_deg_append_le (S.adm _) (S.adm _) h H T.hist) le_rfl

lemma simple (v) : Simple (T.Q v) := (T.silent v).simple

variable [PriceTheory]

lemma silent_chain (j) : S.Silent e (T.chain j) :=
  S.silent_cut_price e T.active T.silent _

lemma silent_lo (i) : S.Silent e (T.lo i) := T.silent_chain _
lemma silent_hi (i) : S.Silent e (T.hi i) := T.silent_chain _

lemma nice_gr {W : S.states} (hW : S.Nice W) (i) : S.Nice (T.gr i W) :=
  (hW.inf (T.silent_hi i).nice).sup (T.silent_lo i).nice

lemma opt_chain (j) :
    S.tape.Opt T.hist (T.g.hi - T.P.grid j) (T.chain j) := by
  rw [show (T.chain j).val = _ from S.cut_price' T.active T.supports _]
  exact (S.tape.delay_good _).opt_leader _

lemma opt_lo (i) : S.tape.Opt T.hist (T.delay i) (T.lo i) := T.opt_chain _

lemma opt_hi (i) : S.tape.Opt T.hist (T.delay i + T.P.mesh) (T.hi i) := by
  rw [delay, T.P.right_eq, ← sub_sub, sub_add_cancel]
  exact T.opt_chain _

lemma score_nonpos (i) {X : S.states} (hX : S.Nice X) : T.score i [] X ≤ 0 := by
  rw [score, List.nil_append]
  have h : S.tape.deg T.hist X + T.delay i * len X ≤ len (S.tape.sol T.hist (T.delay i)) :=
    (S.tape.delay_good T.hist).bound hX.small _
  linear_combination h - (T.opt_lo i).2

private lemma bin_high (i) : -T.P.mesh * T.P.mass i ⊤ ≤ T.score i [] (T.hi i) := by
  rw [Paving.mass, T.P.gr_top]
  rw [score, List.nil_append]
  have h : S.tape.deg T.hist (T.lo i) + (T.delay i + T.P.mesh) * len (T.lo i) ≤
      len (S.tape.sol T.hist (T.delay i + T.P.mesh)) :=
    (S.tape.delay_good T.hist).bound (T.opt_lo i).1 _
  linear_combination h - (T.opt_hi i).2

lemma mask_le_score (i X) (h : X = T.lo i ∨ X = T.hi i) :
    -T.P.mesh * T.P.mass i ⊤ ≤ T.score i [] X := by
  rcases h with rfl|rfl
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr T.P.grid.mesh_nonneg)
      (T.P.mass_nonneg _ _)).trans_eq (T.score_lo ..).symm
  · exact T.bin_high i

private lemma improves (B) {W : S.states} (hW : S.Nice W) :
    S.tape.deg B W ≤
      ∑ i, (S.tape.deg B (T.gr i W) - S.tape.deg B (T.lo i)) := by
  let P : Paving (S.rawFlag (S.price T.Q)) :=
    ⟨T.P.grid, by rw [S.cut_rawFlag, T.P.top]; rfl,
      by rw [S.cut_rawFlag, T.P.bot]; rfl, T.P.regular⟩
  have c j : P.chain j = (T.chain j).val := S.cut_rawFlag _ _
  have c' j : S.tape.Small (P.chain j) := c j ▸ (T.opt_chain j).1
  refine ((S.tape.delay_good B).le_sum_gr (S.tape.deg_bot B) P c' hW.small).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Paving.gr, Paving.lo, Paving.hi, c, c]
  rfl

lemma le_sum_score (H) {W : S.states} (hW : S.Nice W) :
    S.tape.deg (H ++ T.hist) W + T.g.hi * len W - pair T.P.upper (indic W) ≤
      ∑ i, T.score i H (T.gr i W) := by
  rw [indic, T.P.pair_upper, add_sub_assoc]
  unfold score
  rw [Finset.sum_add_distrib]
  refine add_le_add (T.improves _ hW) (le_of_eq ?_)
  change T.g.hi * len (W : Obj S.State) - _ = _
  rw [← T.P.sum_mass W, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (sub_mul _ _ _).symm

lemma le_test {W : S.states} (hW : S.Nice W) :
    S.pay T.Q (indic W) - S.tape.ht W - pair T.P.upper (indic W) ≤
      ∑ i, T.score i [] (T.gr i W) :=
  (sub_le_sub (S.le_deg_charges T.active T.supports W) le_rfl).trans (T.le_sum_score [] hW)

lemma mass_level (i) {u} (hu : S.meter.Level (Set.range e) u) :
    T.P.mass i u = T.P.mass i ⊤ * len u := by
  rw [T.P.mass_eq, Paving.mass, T.P.gr_top, inf_comm, inf_comm u,
    (T.silent_hi i).prod hu, (T.silent_lo i).prod hu, sub_mul]

lemma silent_upper (s) : S.Silent e (cut T.P.upper s) := by
  obtain ⟨j,h⟩ := T.P.cut_upper s
  rw [← h]
  exact T.silent_chain j

lemma score_level {u} (hu : S.meter.Level (Set.range e) u) :
    (len (S.price T.Q) - len T.P.upper) * len u ≤
      ∑ i, T.score i [] (T.gr i u) := by
  have h := T.le_test (W := u) (S.cheap_level hu).nice
  rw [(S.cheap_level hu).raw.ht, sub_zero, S.pair_silent_level e T.silent_upper hu] at h
  rw [sub_mul, S.len_price T.active, Finset.sum_mul]
  refine le_trans (sub_le_sub (Finset.sum_le_sum ?_) le_rfl) h
  intro v _
  rw [S.pair_silent_level e (T.silent v).mem hu, mul_assoc]

end Turn
end OAI.NumberTheory.ShaFiniteness.Model
