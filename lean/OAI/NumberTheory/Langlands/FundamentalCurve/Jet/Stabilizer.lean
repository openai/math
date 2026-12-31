module

import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TangentAPI

/-!
# Tangent stabilizers

Use any collection of probes. Requiring the condition on every translate makes the
stabilizer a subgroup. For collections stable (or dense) under translates one need only
test at 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith

structure Probe (R : Arith) (G : Type) where
  C : R.Bundle
  Y : TimeGroup G → C.Cut

variable {R : Arith} {G : Type} [Group G]

def Probe.shift (q : Probe R G) (z : TimeGroup G) : Probe R G :=
  ⟨q.C,fun w => q.Y (z * w)⟩

variable (Q : Set (Probe R G)) {v : R.Place} (s : Specialization v) (e : v.Eval)

/-- Stabilization by all time-label translates. -/
def Stabilizes (g : TimeGroup G) : Prop :=
  ∀ q ∈ Q, ∀ z, e.tanDist s q.C (q.Y z) (q.Y (z * g)) = 0

theorem Stabilizes.oneTest {Q s e} {g} (h : Stabilizes (v := v) (G := G) Q s e g)
    {q} (hq : q ∈ Q) : e.tanDist s q.C (q.Y 1) (q.Y g) = 0 := by
  simpa only [one_mul] using h q hq 1

section
variable [TangentAPI] [s.Good]

def stabilizer : Subgroup (TimeGroup G) where
  carrier := {g | Stabilizes Q s e g}
  one_mem' := by
    intro q _ z
    simp
  mul_mem' := by
    intro g g' h h' q hq z
    rw [← mul_assoc]
    apply le_antisymm _ (e.tanDist_nonneg ..)
    exact (e.tanDist_triangle s q.C _ (q.Y (z*g)) _).trans
      (by rw [h q hq, h' q hq, add_zero])
  inv_mem' := by
    intro g h q hq z
    rw [e.tanDist_comm]
    simpa using h q hq (z*g⁻¹)

theorem mem_stabilizer {g} : g ∈ stabilizer Q s e ↔ Stabilizes Q s e g := Iff.rfl

theorem closed_stabilizer [TopologicalSpace G] [IsTopologicalGroup G]
    (hc : ∀ q ∈ Q, Continuous q.Y) :
    IsClosed (stabilizer Q s e : Set (TimeGroup G)) := by
  change IsClosed {g | Stabilizes Q s e g}
  unfold Stabilizes
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun q => isClosed_iInter fun hq => isClosed_iInter fun z =>
    isClosed_eq ?_ continuous_const
  rw [continuous_iff_continuousAt]
  exact fun x => e.tendsto_tanDist_of_tendsto s q.C tendsto_const_nhds
    (((hc q hq).comp (continuous_const.mul continuous_id)).tendsto x)

end

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem stabilizes_iff_density [TangentAPI] [s.Good]
    (hc : ∀ q ∈ Q, Continuous q.Y)
    (hd : ∀ q ∈ Q, Dense {z | q.shift z ∈ Q})
    (x y : TimeGroup G) :
    Stabilizes Q s e (x⁻¹ * y) ↔
      ∀ q ∈ Q, e.tanDist s q.C (q.Y x) (q.Y y) = 0 := by
  constructor
  · intro h q hq
    simpa using h q hq x
  · intro h q hq z
    have a : ∀ w, e.tanDist s q.C (q.Y (w*x)) (q.Y (w*y)) = 0 := by
      intro w
      refine closure_minimal (t := {u | e.tanDist s q.C (q.Y (u*x)) (q.Y (u*y)) = 0})
        (fun u hu => h (q.shift u) hu) ?_ (hd q hq w)
      refine isClosed_eq ?_ continuous_const
      rw [continuous_iff_continuousAt]
      intro u
      exact e.tendsto_tanDist_of_tendsto s q.C
        (((hc q hq).comp (continuous_id.mul continuous_const)).tendsto u)
        (((hc q hq).comp (continuous_id.mul continuous_const)).tendsto u)
    simpa [mul_assoc] using a (z*x⁻¹)

variable {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {l : t.Label G}

theorem Match.stabilizes [TangentAPI] {p} [(P.spec p).Good] {e x y} (h : Match l p e x y)
    (hc : ∀ q ∈ Q, Continuous q.Y)
    (hd : ∀ q ∈ Q, Dense {z | q.shift z ∈ Q})
    (ht : ∀ q ∈ Q, Tested l q.C q.Y) :
    Stabilizes Q (P.spec p) e (x⁻¹ * y) :=
  (stabilizes_iff_density Q _ _ hc hd x y).mpr fun q hq => h _ _ (ht q hq)

open Filter Topology

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem TestEstimates.pitch [TangentAPI] {p} [(P.spec p).Good] {C Y}
    (ht : TestEstimates l C Y) (hp : p ∈ t.uses) {h} (hlocal : l.LocalAt p h)
    (e : P.Eval p) (z : TimeGroup G) :
    e.tanDist (P.spec p) C (Y z) (Y (z * Jet.pitch p (h e))) = 0 := by
  refine le_antisymm ?_ (e.tanDist_nonneg ..)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨c,hc,he⟩ := ht ε hε
  have hd : 0 < c * logPrime p *
      min (TimeGroup.scale z) (TimeGroup.scale (z * Jet.pitch p (h e)^ (1:ℤ))) :=
    mul_pos (mul_pos hc (logPrime_pos _))
      (lt_min (TimeGroup.scale_pos _) (TimeGroup.scale_pos _))
  have h1 := he p hp h hlocal e z 1 hd le_rfl
  rw [zpow_one] at hd h1
  simpa only [zero_add] using (e.tanDist_le_win (P.spec p) C hd ..).trans h1

/-- Trivial short-time stabilizer. -/
def ThinStab (P : PrimePlaces R) (p : Nat.Primes) : Prop :=
  ∀ (e : P.Eval p) z, Stabilizes Q (P.spec p) e z → |z.1.toAdd| < logPrime p → z = 1

theorem ThinStab.extract [TangentAPI] {p} [(P.spec p).Good]
    (hs : ThinStab Q P p)
    (hc : ∀ q ∈ Q, Continuous q.Y)
    (hd : ∀ q ∈ Q, Dense {z | q.shift z ∈ Q})
    (ht : ∀ q ∈ Q, Tested l q.C q.Y)
    (hr : RecoveryLaws l) (hp : p ∈ t.uses) :
    ∃ g, l.LocalAt p g ∧ Continuous g ∧ ∀ e, Stabilizes Q (P.spec p) e (pitch p (g e)) :=
  hr.extract p hp (fun e => stabilizer Q (P.spec p) e)
    (fun _ _ _ h => h.stabilizes Q hc hd ht) hs

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [CompactSpace G] in
theorem ThinStab.unique [TangentAPI] {p} [(P.spec p).Good] (hs : ThinStab Q P p)
    {e : P.Eval p} {g g'}
    (h : Stabilizes Q (P.spec p) e (pitch p g)) (h' : Stabilizes Q (P.spec p) e (pitch p g')) :
    g = g' :=
  Spaced.pitch_unique (H := stabilizer Q (P.spec p) e) (hs e) h h'

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
