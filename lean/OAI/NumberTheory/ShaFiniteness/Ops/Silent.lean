module

public import OAI.NumberTheory.ShaFiniteness.Ops.Support
public import OAI.NumberTheory.ShaFiniteness.Flags.Empirical
public import OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq
public import OAI.NumberTheory.ShaFiniteness.Ops.Theory

/-!
# Cuts silent on a surviving block

In the twist construction we reserve an infinite block of addresses.
Call a nice cut silent if it is invariant under the gates there, and
has product intersection lengths against chamber levels there.
The latter property saturates the empirical bound. We show that silent
cuts form a sublattice and prices of simples with silent levels again
have silent levels. Thus expressions generated on the rest of the
addresses can be approximated by simples with silent levels.

This lets us twist using only HN boundaries with product behavior
*exactly*, simplifying the comparison of degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Model
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits

variable {D : Script} [TapeTheory] [FlagTheory.{1}] (S : Model D) (e : ℕ ↪ ℕ)

lemma cheap_level {I} {u} (hu : S.meter.Level I u) : S.Cheap u := by
  obtain ⟨_,⟨c,_,rfl⟩,t,rfl⟩ := hu
  exact S.cheap_eval c t

structure Silent (a : S.states) : Prop where
  nice : S.Nice a
  fixed (g : Gate) : g.On (Set.range e) → S.meter.action g a = a
  prod {u} : S.meter.Level (Set.range e) u → len (a ⊓ u) = len a * len u

lemma silent_level {a} (ha : S.meter.Level (Set.range e)ᶜ a) :
    S.Silent e a where
  nice := (S.cheap_level ha).nice
  fixed g hg := by
    obtain ⟨_,hx,t,rfl⟩ := ha
    have h := congrArg (fun x => cut x t) (hx.fixed hg disjoint_compl_right)
    simpa only [Meter.act, cut_gateAct] using h
  prod hu := ha.len_inf hu S.rate_state disjoint_compl_left

lemma silent_top : S.Silent e ⊤ := S.silent_level e S.meter.level_top
lemma silent_bot : S.Silent e ⊥ := S.silent_level e S.meter.level_bot

private lemma empirical {a : S.states}
    (ha : ∀ g : Gate, g.On (Set.range e) → S.meter.action g a = a)
    {u} (hu : S.meter.Level (Set.range e) u) :
    len (a ⊓ u) ≤ len a * len u := by
  rw [inf_comm, mul_comm]
  exact hu.len_inf_le S.rate_state (Set.infinite_range_of_injective e.injective) ha

private lemma both {a b} (ha : S.Silent e a) (hb : S.Silent e b) :
    S.Silent e (a ⊓ b) ∧ S.Silent e (a ⊔ b) := by
  have f (g : Gate) (h : g.On (Set.range e)) :
      S.meter.action g (a ⊓ b) = a ⊓ b := by rw [map_inf, ha.fixed g h, hb.fixed g h]
  have k (g : Gate) (h : g.On (Set.range e)) :
      S.meter.action g (a ⊔ b) = a ⊔ b := by rw [map_sup, ha.fixed g h, hb.fixed g h]
  have both {u} (hu : S.meter.Level (Set.range e) u) :
      len (a ⊓ b ⊓ u) = len (a ⊓ b)*len u ∧ len ((a ⊔ b) ⊓ u) = len (a ⊔ b)*len u := by
    have h := pair_supermod (indic a) (indic b) (indic u)
    unfold indic at h
    rw [← ind_inf, ← ind_sup, pair_ind, pair_ind, pair_ind, pair_ind, ha.prod hu, hb.prod hu,
      ← add_mul, ← len_val] at h
    constructor <;> linarith [S.empirical e f hu, S.empirical e k hu]
  exact ⟨⟨ha.nice.inf hb.nice,f,fun hu => (both hu).1⟩,
    ⟨ha.nice.sup hb.nice,k,fun hu => (both hu).2⟩⟩

def silent : Set S.states := {a | S.Silent e a}

lemma basis_silent : IsBasisLattice (S.silent e) where
  top_mem := S.silent_top e
  bot_mem := S.silent_bot e
  supClosed _ h _ k := (S.both e h k).2
  infClosed _ h _ k := (S.both e h k).1

variable {x y : S.State}

lemma fixed_silent (hx : ∀ t, S.Silent e (cut x t)) {g : Gate} (hg : g.On (Set.range e)) :
    S.meter.act g x = x := by
  apply cut_ext
  intro t
  rw [Meter.act, cut_gateAct, (hx t).fixed g hg]

lemma pair_silent_level (hx : ∀ t, S.Silent e (cut x t))
    {u} (hu : S.meter.Level (Set.range e) u) :
    pair x (indic u) = len x * len u := by
  rw [← len_ind]
  exact pair_eq_prod S.rate_state _ _ fun t => by rw [pair_ind, len_ind, (hx t).prod hu]

lemma pair_silent_ind {a} (ha : S.Silent e a)
    (hy : ∀ t, S.meter.Level (Set.range e) (cut y t)) :
    pair y (indic a) = len y * len a := by
  unfold indic; rw [← len_ind (X := S.State) a]
  exact pair_eq_prod S.rate_state _ _ fun t => by
    rw [pair_ind, len_ind, inf_comm, ha.prod (hy t), mul_comm]

lemma pair_silent (hx : ∀ t, S.Silent e (cut x t))
    (hy : ∀ t, S.meter.Level (Set.range e) (cut y t)) :
    pair x y = len x * len y :=
  pair_eq_prod₂ S.rate_state _ _ fun s t => (hx s).prod (hy t)

variable [PriceTheory] {p : Nat.Primes} (hp : Unram D.K p)

include hp

lemma silent_cut_price {Q : VPlace D.K p → S.State}
    (h : ∀ v, SimpleOn (S.silent e) (Q v)) (t) :
    S.Silent e (cut (S.price Q) t) := by
  have fix (r) (g : Gate) (hg : g.On (Set.range e)) :
      S.meter.action g (cut (S.price Q) r) = cut (S.price Q) r := by
    have k : S.meter.act g (S.price Q) = S.price Q := by
      rw [← (S.price_law hp).act, funext fun v => S.fixed_silent e (h v).mem hg]
    rw [← cut_gateAct, show gateAct _ _ _ = _ from k]
  refine ⟨S.nice_cut_price_simple hp (fun v => (h v).simple) t, fix t, ?_⟩
  intro u hu
  suffices pair (ind (cut (S.price Q) t)) (ind u) =
      len (ind (cut (S.price Q) t)) * len u by
    simpa only [pair_ind, len_ind]
  refine (Layered.pair_left (ind u)).tight (Layered.len.mul_const (len u))
    (by fun_prop) (by fun_prop) ?_ (S.price Q) ?_ ?_ t
  · rw [pair_ind, top_inf_eq, len_ind, len_top, total_obj, S.rate_state, one_mul]
  · intro r
    rw [pair_ind, len_ind]
    exact S.empirical e (fix r) hu
  · rw [S.len_price hp, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum ?_) (S.support_cheap hp Q (S.cheap_level hu))
    intro v _
    rw [S.pair_silent_level e (h v).mem hu, mul_assoc]

lemma price_lives_silent {Q : VPlace D.K p → S.State}
    (h : ∀ v, Lives (S.basis_silent e).complete (Q v)) :
    Lives (S.basis_silent e).complete (S.price Q) := by
  let d := {x : S.State | SimpleOn (S.silent e) x}
  have cl : Q ∈ closure {Q | ∀ v, Q v ∈ d} := by
    rw [Ops.closure_forall_mem (fun _ => d)]
    exact fun v => (S.basis_silent e).mem_closure_simpleOn_iff.mpr (h v)
  refine closure_induction Q cl ((lives_closed _).preimage (S.continuous_price hp)) ?_
  intro R k t
  exact (S.basis_silent e).subset_complete (S.silent_cut_price e hp k t)

lemma term_lives_silent {M : Menu} {x : (S.site hp M).X}
    (hx : (S.site hp M).Term (Set.range e)ᶜ x) :
    Lives (S.basis_silent e).complete x := by
  induction hx with
  | zero => exact lives_zero _
  | shift _ t ih => exact ih.shift t
  | dil _ t ih => exact ih.dil t
  | sup _ _ ih jh => exact ih.sup jh
  | inf _ _ ih jh => exact ih.inf jh
  | atom c hc =>
    exact S.price_lives_silent e hp (Q := S.meter.eval ∘ c) fun v t =>
      (S.basis_silent e).subset_complete (S.silent_level e ((S.meter.ch_eval (hc v)).level t))

end OAI.NumberTheory.ShaFiniteness.Model
