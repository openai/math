module

public import OAI.NumberTheory.ShaFiniteness.Ops.Compose
public import OAI.NumberTheory.ShaFiniteness.Ops.BasicTheory
import OAI.NumberTheory.ShaFiniteness.Flags.Layered

/-!
# Supporting inequalities for prices

For simple charges, the bid is bounded by pairing against price, with
equality on the price levels. This yields two results also for general
charges:

* support on a fixed nice cut, with penalty its height
* an increment inequality when adding cheap charges
-/

public section

@[elab_as_elim]
lemma OAI.NumberTheory.ShaFiniteness.closure_induction {α : Type*} [TopologicalSpace α] {A : Set α}
    {P : α → Prop} (x : α) (hx : x ∈ closure A) (hc : IsClosed {x | P x})
    (h : ∀ x ∈ A, P x) : P x :=
  closure_minimal (fun _ => h _) hc hx

namespace OAI.NumberTheory.ShaFiniteness.FS
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] [FlagTheory.{1}] [BasicPriceTheory]
    (S : FS D) {p : Nat.Primes} (hp : Unram D.K p)
variable {Q R : VPlace D.K p → S.State}
include hp

section
variable (h : ∀ v, Simple (Q v))
include h

lemma bid_le {X : S.states} (hX : S.Nice X) :
    S.bid Q X ≤ pair (S.price Q) (indic X) := by
  obtain ⟨g,hg⟩ := exists_common_levels h
  rw [S.bid_eq hg (S.adm X), ← S.pair_rawFlag, S.rawFlag_indic, S.raw_price hp hg,
    pair_shift_left, len_ind]
  exact add_le_add (S.tape.deg_le_pair _ hX.small) le_rfl

lemma bid_cut_price (t) :
    S.bid Q (cut (S.price Q) t : S.states).val =
      pair (S.price Q) (ind (cut (S.price Q) t)) := by
  obtain ⟨g,hg⟩ := exists_common_levels h
  let X : S.states := cut (S.price Q) t
  change S.bid Q X = pair (S.price Q) (indic X)
  have k : S.tape.Opt (S.charges g Q) (g.hi - t) X := by
    rw [show X.val = _ from S.cut_price' hp hg t]
    exact (S.tape.delay_good _).opt_leader _
  rw [S.bid_eq hg (S.adm X), ← S.pair_rawFlag, S.rawFlag_indic, S.raw_price hp hg,
    pair_shift_left, len_ind, S.tape.deg_eq_pair k]

lemma nice_cut_price_simple (t) : S.Nice (cut (S.price Q) t : S.states).val :=
  let ⟨_,hg⟩ := exists_common_levels h
  S.nice_cut_price hp hg t

end

lemma support_price (Q : VPlace D.K p → S.State) {X : S.states} (hX : S.Nice X) :
    ∑ v, v.weight * pair (Q v) (indic X) ≤
      pair (S.price Q) (indic X) + S.tape.ht X := by
  refine closure_induction Q (dense_simple.forall_mem _ Q)
    (isClosed_le (by fun_prop) ?_) (fun Q h => ?_)
  · have := S.continuous_price hp
    fun_prop
  · have b := S.bid_le hp h hX
    rw [bid, S.tape.deg_nil] at b
    linarith [S.le_gain h [] X]

lemma support_cheap (Q : VPlace D.K p → S.State) {X} (hX : S.Cheap X) :
    ∑ v, v.weight * pair (Q v) (indic X) ≤ pair (S.price Q) (indic X) := by
  simpa only [hX.raw.ht, add_zero] using S.support_price hp Q hX.nice

omit hp [BasicPriceTheory] in
private lemma weighted_layers (Q : VPlace D.K p → S.State) :
    Layered (fun x => ∑ v, v.weight * pair (Q v) x) :=
  Layered.sum fun v _ => (Layered.pair_right (Q v)).const_mul _

lemma support_lives (Q : VPlace D.K p → S.State)
    {x} (hx : Lives S.cheapLattice x) :
    ∑ v, v.weight * pair (Q v) x ≤ pair (S.price Q) x := by
  refine (S.weighted_layers Q).le (Layered.pair_right _) ?_ x
    (fun t => S.support_cheap hp Q (hx t))
  simp [ind_top, pair_anchor, S.len_price hp]

lemma price_const {x} (hx : Lives S.cheapLattice x) :
    S.price (p := p) (fun _ => x) = x := by
  have k := S.support_lives hp (fun _ => x) hx
  rw [← Finset.sum_mul, VPlace.sum_weight, one_mul, pair_self] at k
  apply dist_eq_zero.mp
  nlinarith [dist_sq_eq (S.price (p := p) fun _ => x) x,
    pow_le_pow_left₀ (size_nonneg _) (S.size_price_const_le hp x) 2]

private lemma increment_simple
    (hQ : ∀ v, SimpleOn S.cheapLattice (Q v))
    (hR : ∀ v, SimpleOn S.cheapLattice (R v)) :
    size (S.price Q) ^ 2 + ∑ v, v.weight * pair (R v) (S.price Q) ≤
      pair (S.price (fun v => cadd (Q v) (R v))) (S.price Q) := by
  rw [← pair_self]
  refine ((Layered.pair_right _).add (S.weighted_layers R)).le
    (Layered.pair_right _) ?_ (S.price Q) ?_
  · simp [ind_top, pair_anchor, S.len_price hp, len_cadd, mul_add, Finset.sum_add_distrib]
  · intro t
    have h := fun v => (hQ v).simple
    rw [← S.bid_cut_price hp h]
    exact (S.le_bid_cadd hQ hR _).trans (S.bid_le hp
      (fun v => (h v).cadd (hR v).simple)
      (S.nice_cut_price_simple hp h t))

lemma increment (hQ : ∀ v, Lives S.cheapLattice (Q v))
    (hR : ∀ v, Lives S.cheapLattice (R v)) :
    size (S.price Q) ^ 2 + ∑ v, v.weight * pair (R v) (S.price Q) ≤
      pair (S.price (fun v => cadd (Q v) (R v))) (S.price Q) := by
  have c := S.continuous_price hp
  let d := {x : S.State | SimpleOn S.cheapLattice x}
  have cl {Q : VPlace D.K p → S.State} (h : ∀ v, Lives S.cheapLattice (Q v)) :
      Q ∈ closure {Q | ∀ v, Q v ∈ d} := by
    rw [Ops.closure_forall_mem (fun _ => d)]
    exact fun v => S.basis_cheap.mem_closure_simpleOn_iff.mpr
      (fun t => S.basis_cheap.subset_complete (h v t))
  refine closure_induction Q (cl hQ) (isClosed_le (by fun_prop) (by fun_prop))
    (fun Q hQ => ?_)
  refine closure_induction R (cl hR) (isClosed_le (by fun_prop) (by fun_prop))
    (fun _ hR => S.increment_simple hp hQ hR)

end OAI.NumberTheory.ShaFiniteness.FS
