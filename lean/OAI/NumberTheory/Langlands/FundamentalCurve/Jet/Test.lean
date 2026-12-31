module

import OAI.NumberTheory.Langlands.PrimeBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Tangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal
public import OAI.NumberTheory.Langlands.RankedGrade
public import OAI.NumberTheory.Langlands.Profile.Thin

/-!
# Motion test

Paper 2, `fc:M:windows`. In the motion argument, instead of working with families of
jets on successive extensions, quantify over one test at a time. The test is a family
of cuts indexed by time and label such that the tape carries the corresponding jet with
the needed properties. This can apply *before* the phase system or level is constructed,
and fits with using only a small seed family on a cover to force uniqueness of the
motion, then adding one more test as needed.

Conventions:
* `Tested`: a test is available with specialization of grades.
* `PreTest`: one replaces the specialization-of-grades hypothesis with the lower bound
on degree, as in Q.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable (l : t.Label G) (C : R.Bundle) (Y : TimeGroup G → C.Cut)

/-- Candidates for a slot test. -/
abbrev Tests (t : Tape P L) (C : R.Bundle) :=
  (B : Box L) → (w : ℝ) → (C.tensor (t.S B w)).Cut

variable (J : Tests t C)

local notation "D" B:arg w:arg f:arg => Port.D (Port.slot B) l w f C

def TestThin : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ c : ℝ, 0 < c ∧
    ∀ {B : Box L} {w} {a b : Profile G} {z}, a ≤ b → b ≤ B.profile →
      (b - a).Thin U c z →
      dist (grCut (D B w b) (D B w a) (J B w))
        (grCut (D B w b) (D B w a) ((tRight (t.S B w).gen).sub (Y z))) ≤
        t.mult * (b - a).mass * ε

structure TestWeak : Prop where
  continuous : Continuous Y
  rank (z) : rk (Y z) = rk (Y 1)
  thin : TestThin l C Y J
  cross {p j A B} (w) {x y} : p ∈ t.uses → Cross p j A B x y →
    (C.obj ◁ₐ t.cross p A B w x y).push
      ((P.spec p).spTensor x y C (t.S A w) (J A w)) =
      (P.spec p).spTensor x y C (t.S B w) (J B w)

structure TestLaws : Prop extends TestWeak l C Y J where
  grade {B : Box L} (w) {a b : Profile G} : a ≤ b → b ≤ B.profile →
    ∀ p ∈ t.uses, ∀ x y, let sp := P.sp p x y (C.tensor (t.S B w))
    grCut (sp (D B w b)) (sp (D B w a)) (sp (J B w)) =
      sp (grCut (D B w b) (D B w a) (J B w))

structure PreTest : Prop extends TestWeak l C Y J where
  rational (z) : C.Rational (Y z)
  scale_d (z) : (C.d (Y z)).toReal = scale z * (C.d (Y 1)).toReal
  degree (B w) :
    (↑(rk (Y 1) * (t.S B w).deg + t.mult * B.moment * (C.d (Y 1)).toReal) : EReal) ≤
      (C.tensor (t.S B w)).d (J B w)

/-- Some test. -/
def Tested : Prop := ∃ J : Tests t C, TestLaws l C Y J

/-- Matching by **all** tests. -/
def Match (p : Nat.Primes) (e : P.Eval p) (z z' : TimeGroup G) : Prop :=
  ∀ (C : R.Bundle) (Y : TimeGroup G → C.Cut), Tested l C Y →
    e.tanDist (P.spec p) C (Y z) (Y z') = 0

/-- The time-log-prime displacement at a label. -/
def pitch {G : Type} (p : Nat.Primes) (g : G) : TimeGroup G :=
  (Multiplicative.ofAdd (logPrime p), g)

/-- Duration estimate at a putative pitch, for given accuracy and depth ratio. -/
def TestEstimate (P : PrimePlaces R) (ε c : ℝ) (p : Nat.Primes) (e : P.Eval p) (h : G) :
    Prop :=
  ∀ (z : TimeGroup G) (j : ℤ), let z' := z * pitch p h ^ j
    ∀ {d : ℝ}, 0 < d → d ≤ c * logPrime p * min (scale z) (scale z') →
      e.winDist (P.spec p) C d (Y z) (Y z') ≤ ε

/-- Duration estimate, uniform on all the primes where a displacement rule holds. -/
def TestEstimates : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ p ∈ t.uses, ∀ h, l.LocalAt p h → ∀ e, TestEstimate C Y P ε c p e (h e)

structure RecoveryLaws : Prop where
  pitch_match (p) (hp : p ∈ t.uses) (e : P.Eval p) :
    ∃ (h : G) (z : TimeGroup G), Match l p e z (z * pitch p h)
  localAt (p) (hp : p ∈ t.uses) (h : P.Eval p → G)
    (hm : ∀ e z z', Match l p e z z' → z⁻¹ * z' ∈ Subgroup.zpowers (pitch p (h e))) :
    l.LocalAt p h
  continuous {p} {h} : p ∈ t.uses → l.LocalAt p h → Continuous h
  estimate (C : R.Bundle) (Y : TimeGroup G → C.Cut) : Tested l C Y → TestEstimates l C Y

class RecoveryAPI : Prop where
  test : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G},
    t.Valid → l.Valid → l.Separation →
    ∀ {C Y J}, PreTest l C Y J → TestLaws l C Y J
  recovery : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G},
    t.Valid → l.Valid → RecoveryLaws l

/-- A period is at least the pitch away in time. -/
def Spaced {G : Type} [Group G] (p : Nat.Primes) (H : Subgroup (TimeGroup G)) : Prop :=
  ∀ z ∈ H, |z.1.toAdd| < logPrime p → z = 1

section
variable {K : Type} [Group K] {p : Nat.Primes}

theorem pitch_reduce (z : TimeGroup K) (g : K) :
    ∃ j : ℤ, (z / pitch p g ^ j).1.toAdd ∈ Set.Ico 0 (logPrime p) := by
  simpa [pitch] using (existsUnique_sub_zsmul_mem_Ico (logPrime_pos p) z.1.toAdd 0).exists

variable {H : Subgroup (TimeGroup K)}

theorem Spaced.eq_zpowers (h : Spaced p H) {g} (hg : pitch p g ∈ H) :
    H = Subgroup.zpowers (pitch p g) := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr hg)
  intro z hz
  obtain ⟨j,hj,hj'⟩ := pitch_reduce (p := p) z g
  have h1 := h _ (H.div_mem hz (H.zpow_mem hg j)) (by rwa [abs_of_nonneg hj])
  exact Subgroup.mem_zpowers_iff.mpr ⟨j,(div_eq_one.mp h1).symm⟩

theorem Spaced.pitch_unique (h : Spaced p H) {g g'} (hg : pitch p g ∈ H)
    (hg' : pitch p g' ∈ H) : g = g' :=
  congrArg Prod.snd (div_eq_one.mp (h _ (H.div_mem hg hg') (by simp [pitch, logPrime_pos])))

end

theorem RecoveryLaws.extract {l} (h : RecoveryLaws (t := t) (G := G) l)
    (p) (hp : p ∈ t.uses) (H : P.Eval p → Subgroup (TimeGroup G))
    (hm : ∀ e z z', Match l p e z z' → z⁻¹ * z' ∈ H e)
    (hs : ∀ e, Spaced p (H e)) :
    ∃ g, l.LocalAt p g ∧ Continuous g ∧ ∀ e, pitch p (g e) ∈ H e := by
  have h1 : ∀ e, ∃ a, pitch p a ∈ H e := by
    intro e
    obtain ⟨a,z,hz⟩ := h.pitch_match p hp e
    exact ⟨a,by simpa using hm _ _ _ hz⟩
  choose g hg using h1
  have loc : l.LocalAt p g := h.localAt p hp g fun e z z' hzz' =>
    (hs e).eq_zpowers (hg e) ▸ hm _ _ _ hzz'
  exact ⟨g,loc,h.continuous hp loc,hg⟩

theorem PreTest.tested [Ambient R] [T2Space G] [SecondCountableTopology G] [RecoveryAPI]
    {l : t.Label G} {C Y J} (h : PreTest l C Y J) (ht : t.Valid)
    (hl : l.Valid) (hs : l.Separation) :
    Tested l C Y :=
  ⟨J,RecoveryAPI.test ht hl hs h⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
