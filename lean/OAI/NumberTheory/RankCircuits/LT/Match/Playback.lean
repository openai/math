module
public import OAI.NumberTheory.RankCircuits.LT.Match.Recorder
public import OAI.NumberTheory.RankCircuits.LT.Match.Strike
public import OAI.NumberTheory.RankCircuits.LT.Finite.Cocenter

/-! A sample trace, computed two ways. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

namespace Recorder

variable {P : Side m K} {A : Parcel K} {r : ℂ} {N : ℕ} (w : Recorder P A r N)

def sample (L : List (Chan E S × ℕ)) (n : ℕ) : ℂ :=
  w.feed.sample m.shape ((m.out,n)::L)

lemma explain (L n) : w.sample L n = w.τ (P.sphereTest L n) := by
  let s (j : w.Live) := scan m.shape (w.feed.read j) ((m.out,n)::L)
  let b (i : w.I) := if h : w.live i then s ⟨i,h⟩ else 0
  have k (i : w.I) : Note (w.v i) (P.sphereTest L n) (b i) := by
    unfold b
    split
    · rename_i h
      exact P.sphereTest_live (w.performs ⟨i,h⟩) (w.root _) _ _
    · exact P.sphereTest_dead (w.dead ‹_›) _ _
  rw [← (w.plays (fun i => (k i).eqn)).tsum_eq]
  change ∑' j : w.Live, w.weight j * s j = ∑' i, w.weight i * b i
  have h : Function.support (fun i => w.weight i * b i) ⊆ {i | w.live i} := by
    intro i hi
    by_contra hn
    change ¬ w.live i at hn
    exact hi (by simp [b,hn])
  exact Eq.trans (tsum_congr (fun j => by simp [b,j.property]))
    (tsum_subtype_eq_of_support_subset h)

lemma swap {L} (v : m.Valid L) (n) :
    w.τ (P.burst L n) = w.τ (P.sphereTest L n) := by
  let t : Parcel K →ₗ[ℂ] ℂ := w.τ.comp (LinearMap.mulLeft ℂ (P.shots L))
  rw [Side.sphereTest, P.shot_out]
  refine P.e.v.cocenter (P.good P.e) t P.σ P.stable ?_ _ _
  intro X Y root h hk stable
  change w.τ (P.shots L * (X * Y)) = w.τ (P.shots L * (Y * X))
  have turn := w.engine.gate.turn root (h.trans hk.symm)
  rw [← mul_assoc, ← (root.commute (P.shots_local v) P.e.disjoint_away).eq,
      mul_assoc, w.cyclic turn stable, mul_assoc]

lemma readout (X) : P.Traces (X * P.D A ^ N) (w.τ X) := by
  have d : Ade.rightLevel K (P.D A) := by
    have := w.engine.gate.D_level.star
    rwa [w.engine.gate.D_self] at this
  have e : X * P.D A ^ N = (X * P.D A ^ (N-1)) * P.D A := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel w.pos]
  have s : (X * P.D A ^ N).Smooth := e.symm ▸ w.engine.ready.smooth.mul_left _
  exact ⟨e.symm ▸ d.mul_left _, _, s.has, (w.read s.has).symm⟩

lemma strikes {L} (v : m.Valid L) (n) :
    P.Traces (P.strike n (P.shots L * P.M A ^ N) N) (w.sample L n) := by
  have e : P.burst L n * P.D A ^ N = P.strike n (P.shots L * P.M A ^ N) N := by
    rw [Side.burst, mul_assoc, w.engine.gate.skip, ← mul_assoc, ← mul_assoc,
        ← ((P.spike_local n).commute (P.shots_local v) P.e.disjoint_away).eq,
        mul_assoc (P.spike n) (P.shots L), Side.strike]
  rw [w.explain, ← w.swap v, ← e]
  exact w.readout _

end Recorder

lemma Side.Gate.local_shots {P : Side m K} {A r} (g : P.Gate A r)
    {L} (v : m.Valid L) (N : ℕ) :
    (P.shots L * P.M A ^ N).Local P.e.away :=
  (P.shots_local v).mul (g.M_local.pow _)

end OAI.NumberTheory.RankCircuits.LT.Match
