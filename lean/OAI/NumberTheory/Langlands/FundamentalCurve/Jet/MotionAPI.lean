module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Stabilizer
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.TanStab
public import OAI.NumberTheory.Langlands.PortAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.KernelCore

/-!
# Tangent stabilizers, motion and restoration for the core

Paper 2, `fc:M:level`, `fc:M:restoration` (split case), inputs toward inertia.
We can work with a Setup (so need not yet have a phase motion rule).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G]
variable (m : Sample P G)

/-- Tangent stabilizer on the core. Works for any sample and prime in principle. -/
def CoreStab (p : Nat.Primes) (e : P.Eval p) (z : TimeGroup G) : Prop :=
  ∀ (C : R.Bundle) (Y : C.Cut), m.Core C Y →
    e.tanDist (P.spec p) C Y (m.act C z Y) = 0

/-- No compact kernel. -/
def CoreVisible (p : Nat.Primes) (e : P.Eval p) : Prop :=
  ∀ g, CoreStab m p e (1, g) → g = 1

variable [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Duration estimates on a motion. -/
def HasEstimate (M : PrimeMotion P G) (C : R.Bundle) (Y : TimeGroup G → C.Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ M.retained, ∀ e, TestEstimate C Y P ε c p e (M.h p e)


variable (l : t.Label G)

/-- Contact test sufficient for the lower inclusion in inertia.

Thin probes at identity and displacement `z`. At arbitrarily broad widths, the
corresponding interpolation kernels are incident in the indicated direction at the
tangent; the second probe has comparable mass. Positive-duration incidence implies
the tangent condition automatically.
-/
def TouchesPitch (p : Nat.Primes) (e : P.Eval p) (z : TimeGroup G) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ U ∈ 𝓝 (1 : TimeGroup G), ∀ c : ℝ, 0 < c →
    ∃ f g : Profile G, f.Thin U c 1 ∧ g.Thin U c z ∧ 0 < g.mass ∧ f.mass ≤ A * g.mass ∧
      ∃ᶠ w : ℝ in atTop,
        e.tanGap (P.spec p) (t.T w) (l.kernel w f) (l.kernel w g) = 0

/-- Core stabilizer structure at a tape prime.

* At primes with motion rule, it is the cyclic group of that displacement.
* At visible primes can restore the motion.
* Any other tape prime: we still get the full cyclic pitch on the time projection;
  and one can test membership via kernels.
-/
structure CoreMotionLaws (l : t.Label G) (m : Sample P G) : Prop where
  tested (C Y) : m.Core C Y → Tested l C (fun z => m.act C z Y)
  mul {p} : p ∈ t.uses → ∀ {e z z'},
    CoreStab m p e z → CoreStab m p e z' → CoreStab m p e (z * z')
  zpow {p} : p ∈ t.uses → ∀ {e z}, CoreStab m p e z → ∀ j : ℤ, CoreStab m p e (z ^ j)
  closed {p} : p ∈ t.uses → ∀ e, IsClosed {z | CoreStab m p e z}
  pitch_exists {p} : p ∈ t.uses → ∀ e, ∃ g, CoreStab m p e (pitch p g)
  time {p} : p ∈ t.uses → ∀ {e z}, CoreStab m p e z →
    ∃ j : ℤ, z.1.toAdd = j * logPrime p
  local_iff {p} : p ∈ t.uses → ∀ {h}, l.LocalAt p h → ∀ e z,
    CoreStab m p e z ↔ z ∈ Subgroup.zpowers (pitch p (h e))
  restore {p} : p ∈ t.uses → (∀ e, CoreVisible m p e) →
    ∃ h, Continuous h ∧ l.LocalAt p h
  kernel {p} : p ∈ t.uses → ∀ {e z}, CoreStab m p e z →
    ∀ {w : ℝ}, 0 ≤ w → ∀ f, e.tanDist (P.spec p) (t.T w)
      (l.kernel w f) (l.kernel w (f.right z)) = 0
  touches {p} : p ∈ t.uses → ∀ {e z}, TouchesPitch l p e z → CoreStab m p e z

class MotionAPI : Prop extends RecoveryAPI where
  motion : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → t.Full → CoreMotionLaws l m
  matching : ∀ {R : Arith} {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] {M : PrimeMotion P G} {C : R.Bundle} {Y : TimeGroup G → C.Cut},
    P.ValidOn M.retained → HasEstimate M C Y → Continuous Y →
    (∀ z z' w, dist (Y (z*w)) (Y (z'*w)) = dist (Y z) (Y z')) →
    M.sample.Matching C Y

omit [TopologicalSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem TestEstimates.hasEstimate {l : t.Label G} {C Y} (h : TestEstimates l C Y)
    {M : PrimeMotion P G} (hsub : M.retained ⊆ t.uses)
    (hl : ∀ p ∈ M.retained, l.LocalAt p (M.h p)) :
    HasEstimate M C Y := by
  intro ε hε
  obtain ⟨c,hc,h'⟩ := h ε hε
  exact ⟨c,hc,fun p hp => h' p (hsub hp) _ (hl p hp)⟩

variable [Ambient R] [T2Space G] [SecondCountableTopology G] [MotionAPI]

theorem Setup.estimate {l : t.Label G} {m : Sample P G} (h : Setup l m) (ht : t.Full)
    {C Y} (hc : m.Core C Y) :
    TestEstimates l C (fun z => m.act C z Y) :=
  (RecoveryAPI.recovery h.tape h.label).estimate _ _
    ((MotionAPI.motion h ht).tested _ _ hc)

variable [SetupAPI] {l} {M : PrimeMotion P G}

theorem phase_estimate (h : l.Phase M) (ht : t.Full) {C Y} (hc : M.sample.Core C Y) :
    HasEstimate M C (fun z => M.sample.act C z Y) :=
  (h.jetSetup.estimate ht hc).hasEstimate h.subset fun _ hp => h.localAt hp

theorem phase_stab (h : l.Phase M) (ht : t.Full) {p} (hp : p ∈ M.retained) (e z) :
    CoreStab M.sample p e z ↔ z ∈ Subgroup.zpowers (pitch p (M.h p e)) :=
  (MotionAPI.motion h.jetSetup ht).local_iff (h.subset hp) (h.localAt hp) e z

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections

theorem tanStab_iff_coreStab
    {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
    {G : Type} [Group G] [TopologicalSpace G]
    (m : Sample P G) (D : R.wires.SubRightAct (TimeGroup G))
    (mem : ∀ (X : R.N) x, D.sub.mem x ↔ m.Core (R.ofN X) x)
    (eval : ∀ (X : R.N) x, D.sub.mem x → ∀ z,
      D.eval z x = (m.act (R.ofN X) z x : R.wires.pred X))
    (p e z) :
    D.TanStab (P.spec p) e z ↔ CoreStab m p e z := by
  constructor
  · intro h C Y hy
    have hy' := (mem hy.neutral.inN Y).mpr hy
    have := h _ _ hy'
    rw [eval _ _ hy'] at this
    exact this
  · intro h X x hx
    rw [eval X x hx]
    exact h _ _ ((mem X x).mp hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
