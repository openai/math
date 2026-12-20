module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Theory
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Inside
public import OAI.NumberTheory.ShaFiniteness.Ops.BasicTheory
public import OAI.NumberTheory.ShaFiniteness.Tape.Profile

/-!
# Utilities on reconstruction lifts

Passing states, history charges, optimizers.
-/

public section

namespace OAI.NumberTheory.ShaFiniteness.Pack
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Filter Topology

variable [TapeTheory] {D : Script} {P : Pack D}

lemma valid_rounds {p : Nat.Primes} (hp : Unram D.K p) (g : Levels)
    {a : VPlace D.K p → Fin g.n → P.Cuts} (h : ∀ v i, P.Bounded (a v i)) :
    P.Valid (g.rounds a) where
  active := (g.rounds_at a).imp fun v e => by rw [e]; exact hp
  bounded := (g.on_rounds ..).mpr h

namespace Transfer
variable {S : FS D} (r : P.Transfer S)

lemma lift_motion {X} (h : P.Good X) (g : Gate) :
    r.lift (fun i => (P.S i.1).tape.motion (P.e g) (X i)) =
      S.tape.motion g (r.lift X) :=
  r.lift_gate h g

lemma nice_lift {X} (h : P.Bounded X) (k : ∀ i, (P.S i.1).tape.Sp (X i)) :
    S.Nice (r.lift X) :=
  ⟨r.fine h, r.sp h.good k⟩

lemma cheap_lift {X} (h : P.Bounded X) (k : Tendsto (P.score [] X) ultra (𝓝 0)) :
    S.tape.Cheap (r.lift X) := by
  have small := (r.fine h).small
  obtain ⟨_, t, le⟩ := r.deg h P.valid_nil
  rw [tendsto_nhds_unique t k, History.instCut_nil, S.tape.deg_nil] at le
  exact ⟨small, le_antisymm (neg_nonneg.mp (nonneg_of_mul_nonneg_right le P.pos))
    small.ht_nonneg⟩

lemma opt_lift {B} (k : P.Valid B) {X} (h : P.Bounded X) (w : ℝ)
    (e : ∀ n, P.score B X n + w * P.wt X n = P.value B w n) :
    S.tape.Opt (B.instCut r.lift) w (r.lift X) := by
  obtain ⟨c,t,le⟩ := r.deg h k
  have ev := tendsto_nhds_unique (r.value k w)
    ((t.add ((r.len_lift h.good).const_mul w)).congr e)
  have small := (r.fine h).small
  exact ⟨small, le_antisymm (S.tape.le_len_sol _ small _)
    ((mul_le_mul_iff_right₀ P.pos).mp (by rw [ev]; linarith))⟩

lemma lift_rounds [FlagTheory.{1}] {p} (g : Levels) {a : VPlace D.K p → Fin g.n → P.Cuts}
    (Q : VPlace D.K p → S.State)
    (h : ∀ v i, r.lift (a v i) = (cut (Q v) (g i.succ) : S.states).val) :
    (g.rounds a).instCut r.lift = S.charges g Q := by
  rw [g.instCut_rounds, S.charges_eq]
  simp_rw [h]

end Transfer
end OAI.NumberTheory.ShaFiniteness.Pack
