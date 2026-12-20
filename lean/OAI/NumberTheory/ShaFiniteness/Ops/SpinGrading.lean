module

public import OAI.NumberTheory.ShaFiniteness.Ops.SpinLift
public import OAI.NumberTheory.ShaFiniteness.Ops.Grading

/-!
# Grading by a spin

On a state cut we take binwise associated graded and lift through
reconstruction. The first-charge estimates guarantee this takes nice
cuts to nice cuts, hence states to states — also that it assigns cheap
cuts to survivor levels. Their complementations survive by exact
splitting at bin boundaries.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model.Spin
open OAI.NumberTheory.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : Model D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}
variable [PriceTheory]
    {Q : VPlace D.K q → S.State} {H : S.states}
    (s : S.Spin e p Q H)

/-- Grade a varying input. -/
def seq (x : ℕ → S.states) : s.Family := fun n j => (s.t n).gr j (x n)

/-- Grade a fixed input. -/
abbrev flat (a : S.states) := s.seq (fun _ => a)

omit [PriceTheory] in
lemma inside (x) : s.Inside (s.seq x) :=
  ⟨fun n _ => (s.t n).P.lo_le_gr .., fun n _ => (s.t n).P.gr_le_hi ..⟩

omit [PriceTheory] in
lemma tends_pay (x) :
    Tendsto (fun n => S.pay (s.t n).Q x) atTop (𝓝 (S.pay Q x)) :=
  tendsto_finsetSum _ (fun v _ =>
    ((tendsto_pi_nhds.mp s.approx v).pair tendsto_const_nhds).const_mul _)

lemma lower_nice {a : S.states} (h : S.Nice a) :
    s.Lower (s.flat a)
      (S.pay Q (indic a) - S.tape.ht a - pair (S.price Q) (indic a)) where
  toInside := s.inside _
  nice n _ := (s.t n).nice_gr h _
  bound := ⟨_, ((s.tends_pay _).sub tendsto_const_nhds).sub (s.upper.pair tendsto_const_nhds),
    fun n => (s.t n).le_test h⟩

lemma lower_level {a} (h : S.meter.Level (Set.range e) a) :
    s.Lower (s.flat a) 0 where
  toInside := s.inside _
  nice n _ := (s.t n).nice_gr (S.cheap_level h).nice _
  bound := by
    have t := (s.tends_price.len.sub s.upper.len).mul_const (len a)
    rw [sub_self, zero_mul] at t
    exact ⟨_, t, fun n => (s.t n).score_level h⟩

omit [PriceTheory] in
private lemma split_levels {a b X} (ha : S.meter.Level (Set.range e) a)
    (hb : S.meter.Level (Set.range e) b) (c : IsCompl a b) (h : S.Silent e X) :
    (a ⊓ X) ⊔ (b ⊓ X) = X := by
  refine eq_of_len_eq (sup_le inf_le_right inf_le_right) ?_
  have k := len_val (a ⊓ X) (b ⊓ X)
  rw [(c.disjoint.mono inf_le_left inf_le_left).eq_bot, len_bot, zero_add] at k
  rw [k, inf_comm, inf_comm b, h.prod ha, h.prod hb, ← mul_add, ← len_val,
    c.inf_eq_bot, c.sup_eq_top, len_bot, zero_add, len_top, total_obj, S.rate_state, mul_one]

lemma cover {a b} (ha : S.meter.Level (Set.range e) a)
    (hb : S.meter.Level (Set.range e) b) (c : IsCompl a b) :
    s.flat a ⊔ s.flat b = fun n => (s.t n).hi := by
  funext n j
  change (_ ⊔ _) ⊔ (_ ⊔ _) = _
  rw [sup_sup_sup_comm, split_levels ha hb c ((s.t n).silent_hi j), sup_idem,
    sup_eq_left.mpr ((s.t n).P.lo_le_hi j)]

lemma motion (g a) :
    s.flat (S.motion (Gate.rename e g) a) =
      fun n j => S.motion (Gate.rename e g) (s.flat a n j) := by
  funext n j
  change _ = S.motion _ ((_ ⊓ _) ⊔ _)
  rw [OrderIso.map_sup, OrderIso.map_inf, ((s.t n).silent_hi j).motion, ((s.t n).silent_lo j).motion]
  rfl

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (i : Bool)

lemma gap_seq {x y : ℕ → S.states} {a b} (hx : Tendsto x atTop (𝓝 a))
    (hy : Tendsto y atTop (𝓝 b)) :
    gap (d.lift i (s.seq x)) (d.lift i (s.seq y)) ≤ (s.m i)⁻¹ * gap a b :=
  (le_inv_mul_iff₀ (s.pos i)).mpr (le_of_tendsto_of_tendsto' (d.gap_lift i
    (s.inside x) (s.inside y)) ((hx.gap hy).mono_left ultra_le)
    fun n => (s.t n).P.sum_gap_gr ..)

lemma push : Push (s.m i)⁻¹ (fun a => d.lift i (s.flat a)) where
  nonneg := (inv_pos.mpr (s.pos i)).le
  bot := (congrArg _ (funext fun n => funext fun j => (s.t n).P.gr_bot j)).trans (d.lift_lo i)
  top := (congrArg _ (funext fun n => funext fun j => (s.t n).P.gr_top j)).trans (d.lift_hi i)
  gap_le _ _ := d.gap_seq i tendsto_const_nhds tendsto_const_nhds

lemma mem_states (a) : d.lift i (s.flat a) ∈ (d.out i).states :=
  closure_induction a (S.dense_fin a)
    ((d.out i).states.isClosed.preimage (d.push i).continuous)
    (fun _ h => (d.nice_lift i (s.lower_nice h)).mem_states)

def g (a : S.states) : (d.out i).states := ⟨_, d.mem_states i a⟩

lemma lift_seq {x : ℕ → S.states} {a} (hx : Tendsto x atTop (𝓝 a)) :
    d.lift i (s.seq x) = (d.g i a).val := by
  have p := d.gap_seq i hx (tendsto_const_nhds (x := a))
  have q' := d.gap_seq i (tendsto_const_nhds (x := a)) hx
  rw [gap_self, mul_zero] at p q'
  exact le_antisymm (gap_eq_zero.mp (le_antisymm p (gap_nonneg ..)))
    (gap_eq_zero.mp (le_antisymm q' (gap_nonneg ..)))

lemma rank (a) :
    Tendsto (fun n => ∑ j ∈ s.sel i n, (s.t n).P.mass j a)
      ultra (𝓝 (s.m i * len (d.g i a))) :=
  d.len_lift i (s.inside (fun _ => a))

lemma len_level {a} (ha : S.meter.Level (Set.range e) a) :
    len (d.g i a) = len a := by
  apply mul_left_cancel₀ (s.pos i).ne'
  refine tendsto_nhds_unique (d.rank i a) ?_
  simp_rw [Turn.mass_level _ _ ha, ← Finset.sum_mul]
  exact ((s.mass i).mono_left ultra_le).mul_const _

lemma split (a) : len (H ⊓ a) = len H * len (d.g true a) := by
  apply mul_left_cancel₀ (s.pos true).ne'
  rw [mul_left_comm _ (len H)]
  exact tendsto_nhds_unique ((s.split a).mono_left ultra_le)
    ((d.rank true a).const_mul (len H))

def grading : S.Grading e where
  out := d.out
  wt := s.wt
  pos := s.wt_pos
  sum_one := s.sum_one
  g := d.g
  mono i := (d.push i).mono
  top i := Subtype.ext (d.push i).top
  len_eq a := by
    refine tendsto_nhds_unique
      (s.combine (f := fun n j => (s.t n).P.mass j a) (fun i => d.rank i a)) ?_
    simp_rw [Paving.sum_mass]
    exact tendsto_const_nhds
  gate i k a := Subtype.ext ((congrArg _ (s.motion k a)).trans
    (d.lift_motion i (s.inside (fun _ => a)) k))
  cheap i _ ha := d.cheap_lift i (s.lower_level ha)
  len_level i := d.len_level i
  cover i a b ha hb c := Subtype.ext (by
    change d.lift i (s.flat a) ⊔ d.lift i (s.flat b) = ⊤
    rw [← d.lift_sup i (s.inside _) (s.inside _), s.cover ha hb c, d.lift_hi])

end Duo
end OAI.NumberTheory.ShaFiniteness.Model.Spin
