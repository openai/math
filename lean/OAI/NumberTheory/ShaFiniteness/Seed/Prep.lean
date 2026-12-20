module

public import OAI.NumberTheory.ShaFiniteness.Seed.Move
public import OAI.NumberTheory.ShaFiniteness.Pad.API
public import OAI.NumberTheory.ShaFiniteness.Seed.Sizes
import OAI.NumberTheory.ShaFiniteness.Twist.ZeroCost
import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary.Blocks
import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary.Proof

/-!
# Preparing fields for the seed construction

The auxiliary tiny-height point. Bounds for its field of definition,
allowing the D-grid and a single conjugate. Collecting costs
in a format additive under compositum (`Wallet`).
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

open Filter

structure Game (E : Geo) (S : Finset Nat.Primes) (u : Param)
    (p : Nat.Primes) (M : ℕ) (T : Twist E) (c : ℝ) (q : Nat.Primes) (U : Pt) : Prop
    extends Input E S u p M T where
  good : ∀ r ∉ S, E.Good r
  card : (S.card : ℝ) ≤ u.L
  logs : ∑ r ∈ S, log r.val ≤ u.L
  cheap : CheapSpan E c
  csmall : c ≤ u.L
  qgood : E.Good q
  qsmall : log q.val ≤ u.L
  tiny : OAI.NumberTheory.ShaFiniteness.height E U ≤ exp (-u.P)

variable {E : Geo} {S : Finset Nat.Primes} {u : Param} {p q : Nat.Primes}
  {M : ℕ} {T : Twist E} {c : ℝ} {U : Pt}
  {K : Amb} [NumberField K]

lemma Game.pgood (h : Game E S u p M T c q U) : E.Good p :=
  h.good p h.clean

lemma Game.ne (h : Game E S u p M T c q U) : p ≠ q := by
  rintro rfl
  exact (show u.L < u.P by money).not_ge (h.low.trans h.qsmall)

lemma Game.log_le (h : Game E S u p M T c q U) {r} (hr : r ∈ S) : log r.val ≤ u.L :=
  le_trans (Finset.single_le_sum (f := fun s : Nat.Primes => log s.val)
    (fun s _ => log_nonneg (Nat.one_le_cast.mpr s.property.one_lt.le)) hr) h.logs

structure Wallet (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes)
    (K : Amb) [NumberField K] (a : ℝ) : Prop where
  unram : Unram K p
  deg : log (finrank ℚ K) ≤ a * u.P ^ 104
  rd : rdLog K ≤ a * u.P ^ 220
  exc : ∀ r ∈ S, ∀ e : Pad r, localDiff K e ≤ a * (1e15 * u.L)

structure Ready {E : Geo} (S : Finset Nat.Primes) (u : Param) (p : Nat.Primes)
    (T : Twist E) (U : Pt) (K : Amb) [NumberField K] : Prop
    extends Wallet S u p K 4 where
  defined : T.Defined K U
  grid : EC.grid u.D ≤ Defined E K

lemma Ready.cost (h : Ready S u p T U K) : adelicCost K ≤ u.P ^ 230 := by
  unfold adelicCost
  have := log_finrank_nonneg K
  grw [h.deg, h.rd]
  money

@[local instance] private lemma tt_ne (p : Nat.Primes) : NeZero (twoOrThree p) :=
  ⟨(lt_of_lt_of_le (by decide) (two_le_twoOrThree p)).ne'⟩

private lemma not_dvd_twoOrThree (p : Nat.Primes) : ¬ p.val ∣ twoOrThree p :=
  p.property.coprime_iff_not_dvd.mp (twoOrThree_coprime p)

variable [Pads]

private lemma Wallet.sup {a b : ℝ} {L : Amb} [NumberField L]
    (h : Wallet S u p K a) (h' : Wallet S u p L b) :
    Wallet S u p (K ⊔ L) (a+b) where
  unram := Pads.unram_sup h.unram h'.unram
  deg := (log_finrank_sup K L).trans (by rw [add_mul]; exact add_le_add h.deg h'.deg)
  rd := (Pads.rdLog_sup ..).trans (by rw [add_mul]; exact add_le_add h.rd h'.rd)
  exc r hr e := (Pads.localDiff_sup ..).trans (by
    rw [add_mul]
    exact add_le_add (h.exc r hr e) (h'.exc r hr e))

private lemma Wallet.map {a : ℝ} (h : Wallet S u p K a) (g : AutC) :
    Wallet S u p (K.map g.toRingHom.toRatAlgHom) a where
  unram := Pads.unram_map g h.unram
  deg := (log_finrank_map ..).trans_le h.deg
  rd := (Pads.rdLog_map ..).trans_le h.rd
  exc r hr _ := (Pads.localDiff_map ..).trans_le (h.exc r hr _)

private lemma Game.grid_wallet (h : Game E S u p M T c q U) :
    Wallet S u p (gridField E u.D) 1 where
  unram := unram_gridField h.pgood (good_not_dvd_D h.pgood u)
  deg := (log_finrank_gridField_le ..).trans (by money)
  rd := (rdLog_gridField E S h.good u.D).trans (by grw [h.logs]; money)
  exc r hr e := (Pads.localDiff_bound _ e).trans (by
    grw [h.log_le hr, log_finrank_gridField_le]
    money)

private lemma Game.aux_wallet (h : Game E S u p M T c q U)
    (hd : finrank ℚ K ≤ M^2)
    (hc : adelicCost K ≤ u.P ^ 220)
    (hl : ∀ r ∈ insert p S, ∀ e : Pad r, ∃ j : ℕ, ∀ g : AutC, Fixes g (padQ e) →
      (∀ A ∈ grid ((twoOrThree r)^j), E.auto g A = A) → Fixes g K) :
    Wallet S u p K 1 where
  unram := Pads.unram_iff_inertia.mpr (by
    intro e g hi
    obtain ⟨j,hj⟩ := hl p (Finset.mem_insert_self ..) e
    have hu : Unram (gridField E ((twoOrThree p)^j)) p :=
      unram_gridField h.pgood (fun hd => not_dvd_twoOrThree p (p.property.dvd_of_dvd_pow hd))
    exact hj g (fixes_padQ_of_inertia hi) (fixes_gridField.mp
      (Pads.unram_iff_inertia.mp hu e g hi)))
  deg := (log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hd)).trans (by
    rw [Nat.cast_pow, log_pow]
    grw [h.logM]
    money only)
  rd := by
    rw [one_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) hc
  exc r hr e := by
    obtain ⟨j,hj⟩ := hl r (Finset.mem_insert_of_mem hr) e
    refine le_trans (Pads.localDiff_le ?_) ((localDiff_gridField_pow E _ j e (not_dvd_twoOrThree r)).trans ?_)
    · exact fun g hi hf => hj g (fixes_padQ_of_inertia hi) (fixes_gridField.mp hf)
    · grw [h.log_le hr]
      money only [twoOrThree_le r, NeZero.pos (twoOrThree r)]

lemma prepare (E : Geo) (S : Finset Nat.Primes)
    (good : ∀ p ∉ S, E.Good p) :
    ∀ᶠ u in large, ∀ (p : Nat.Primes) (M : ℕ) (T : Twist E), Input E S u p M T →
      ∃ c q U, ∃ (F : Amb) (_ : NumberField F),
        Game E S u p M T c q U ∧
        Ready S u p T U F ∧
        ∀ g, Ready S u p T U (joinConj F g) := by
  obtain ⟨q,hq⟩ := Infinite.exists_notMem_finset S
  obtain ⟨c,hc⟩ := exists_cheapSpan E
  have big (x : ℝ) := Param.tendsto_L.eventually (eventually_ge_atTop x)
  filter_upwards [big S.card, big (∑ r ∈ S, log r.val), big c, big (log q.val),
    zero_cost E S good, auxiliary E S good] with u hcard hlogs hc' hq' hz ha p M T hin
  obtain ⟨K, _, U, hU, _, ht, hd, hcost, hl⟩ := ha p M T hin (hz p M T hin)
  have h : Game E S u p M T c q U :=
    ⟨hin,good,hcard,hlogs,hc,hc',good q hq,hq',ht⟩
  let F := K ⊔ gridField E u.D
  have hu : T.Defined F U := hU.mono le_sup_left
  have hg : grid u.D ≤ Defined E F := gridField_le.mp le_sup_right
  have w := (h.aux_wallet hd hcost hl).sup h.grid_wallet
  have four : (1:ℝ)+1+(1+1) = 4 := by norm_num
  refine ⟨c,q,U,F,inferInstance,h,⟨?_,hu,hg⟩,fun g =>
    ⟨?_,hu.mono le_sup_left,hg.trans (Defined.mono le_sup_left)⟩⟩
  · simpa only [sup_idem,four] using w.sup w
  · rw [← four]
    exact w.sup (w.map g)

end Seed
end OAI.NumberTheory.ShaFiniteness
