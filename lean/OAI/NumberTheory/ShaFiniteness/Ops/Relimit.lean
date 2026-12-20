module

public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
public import OAI.NumberTheory.ShaFiniteness.Ops.MeterLimit
public import OAI.NumberTheory.ShaFiniteness.Flags.Dial

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology

variable [TapeTheory] [FlagTheory.{1}] {D : Script} {p : Nat.Primes}

namespace FS
variable [BasicPriceTheory] (S : FS D) (hp : Unram D.K p)
include hp

lemma price_const_anchor (a : ℝ) : S.price (p := p) (fun _ => anchor a) = anchor a := by
  have h := S.price_shift hp 0 (fun _ => a)
  rw [S.price_zero hp, ← Finset.sum_mul, VPlace.sum_weight, one_mul] at h
  exact h

lemma cap_price {a b} {x : VPlace D.K p → S.State}
    (h : ∀ v, InCap a b (x v)) : InCap a b (S.price x) :=
  ⟨(S.price_const_anchor hp a).symm.trans_le (S.price_mono hp (fun v => (h v).1)),
    (S.price_mono hp (fun v => (h v).2)).trans_eq (S.price_const_anchor hp b)⟩

end FS

namespace Ops

/-- Single-bin compactness data for a sequence of models.
The filter will be a free ultrafilter. -/
structure Relimit (l : Filter ℕ) (S : ℕ → Model D) (T : FS D) where
  m : CutMatch l (fun n => (S n).State) T.State
  move (g : Gate) {A a} :
    m.Rel A a → m.Rel (fun n => (S n).motion g (A n)) (T.motion g a)
  cheap (A) :
    (∀ n, (S n).Cheap (A n)) → ∃ a, m.Rel A a ∧ T.Cheap a
  /-- Match the greatest optimizers at delays regular in the output. -/
  optimizer {p : Nat.Primes} (hp : Unram D.K p) (g : Levels)
      (x : (n : ℕ) → VPlace D.K p → (S n).State) (y : VPlace D.K p → T.State)
      (hx : ∀ n v, g.Supports (x n v)) (hy : ∀ v, g.Supports (y v))
      (match_levels : ∀ v (i : Fin g.n), m.Rel
        (fun n => cut (x n v) (g i.succ)) (cut (y v) (g i.succ)))
      (free : ∀ n v (i : Fin g.n), (S n).Cheap (cut (x n v) (g i.succ)))
      (t : ℝ) (ht : ContinuousAt (cut (T.price y)) t) :
    m.Rel (fun n => cut ((S n).price (x n)) t) (cut (T.price y) t)

namespace Relimit

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → Model D} {T : FS D} (r : Relimit l S T)

lemma exists_meter :
    ∃ b : Meter T.State, b.action = T.motion ∧ (∀ v t, T.Cheap (cut (b.dial v) t)) ∧
      ∀ z t, r.m.Rel (fun n => cut ((S n).meter.eval z) t) (cut (b.eval z) t) := by
  choose A hA hC using fun v t => r.cheap _ fun n => (S n).cheap_dial v t
  obtain ⟨b,e,h⟩ := r.m.exists_meter (fun n => (S n).meter) T.motion
    (fun n => (S n).rate_state.trans T.rate_state.symm)
    (fun g _ _ k => by simp only [Model.action]; exact r.move g k)
    (fun v t => ⟨_, hA v t⟩)
  refine ⟨b,e,fun v t => ?_, fun z t => ?_⟩
  · rw [r.m.eq (h v t) (hA v t) (fun _ => rfl)]
    exact hC v t
  · simp only [Meter.eval, Meter.act, cut_gateAct, Model.action, e]
    exact r.move _ (h _ _)

variable [PriceTheory] (hp : Unram D.K p)
include hp

omit [l.NeBot] in
lemma lim_price
    (x : (n : ℕ) → VPlace D.K p → (S n).State) (y : VPlace D.K p → T.State)
    (h : ∀ v t, r.m.Rel (fun n => cut (x n v) t) (cut (y v) t))
    (cheap : ∀ n v t, (S n).Cheap (cut (x n v) t))
    (law : ∀ n v, displ 0 (x n v) = displ 0 (y v)) :
    r.m.Lim (fun n => (S n).price (x n)) (T.price y) := by
  apply r.m.lim_of_approx
  intro ε he
  obtain ⟨i, hi⟩ := (eventually_all.mpr (fun v =>
    Metric.tendsto_nhds.mp (Levels.tendsto_round_approx (y v)) ε he)).exists
  let g := Levels.approx i
  refine ⟨fun n => (S n).price (fun v => g.round (x n v)),
    T.price (fun v => g.round (y v)), ?_, fun n => ?_, ?_⟩
  · exact r.m.lim_of_cap (fun n => (S n).rate_state) T.rate_state
      (fun n => (S n).cap_price hp (fun _ => (g.supports_round _).cap))
      (T.cap_price hp (fun _ => (g.supports_round _).cap))
      (r.optimizer hp g _ _ (fun _ _ => g.supports_round _) (fun _ => g.supports_round _)
        (fun _ _ => by simp only [g.cut_round]; exact h _ _)
        (fun _ _ _ => by rw [g.cut_round]; exact cheap ..))
  · apply ((S n).lipschitz_price hp |>.dist_le_mul ..).trans_lt
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_lt_iff he).mpr fun v =>
      (g.dist_round_congr (law ..)).trans_lt (hi v)
  · apply (T.lipschitz_price hp |>.dist_le_mul ..).trans_lt
    rw [NNReal.coe_one, one_mul]
    exact (dist_pi_lt_iff he).mpr hi

include r in
lemma compact {M : Menu} (menu : M ≤ T.menu)
    (fees : ∀ b : Fee D, b.Valid M → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, T.fee b ≤ (S n).fee b + ε) :
    ∃ t : Requested D M, Nonempty (Transfer l (fun n => (S n).site hp M) (t.val.site hp M)) := by
  obtain ⟨b,a,c,h⟩ := r.exists_meter
  let out : Model D := ⟨T,b,a,c⟩
  refine ⟨⟨out, menu⟩, ⟨{
    budget := ?_
    Rel := r.m.Lim
    atom := ?_
    zero := r.m.lim_zero
    shift := CutMatch.Lim.shift
    dil := CutMatch.Lim.dil
    sup := CutMatch.Lim.sup
    inf := CutMatch.Lim.inf
    trace := CutMatch.Lim.trace
    size_limit := CutMatch.Lim.tendsto_size
  }⟩⟩
  · intro f ε he
    change ∀ᶠ n in l, out.budget M f ≤ (S n).budget M f + ε
    by_cases w : f.Valid M
    · simp only [Model.budget_valid _ w]
      exact fees f w ε he
    · simp only [Model.budget_invalid _ w, zero_add]
      exact .of_forall fun _ => he.le
  · intro z
    exact r.lim_price hp (fun n v => (S n).meter.eval (z v)) (fun v => b.eval (z v))
      (fun v => h (z v)) (fun n v => (S n).cheap_eval (z v))
      (fun n v => by rw [Meter.law_eval, Meter.law_eval, FS.rate_state, FS.rate_state])

end Relimit
end Ops
end OAI.NumberTheory.ShaFiniteness
