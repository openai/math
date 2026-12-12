module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import OAI.NumberTheory.Transcendence.IteratedPeriods.PeriodDiskLimits
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.PolarizationTwist

/-!
# Dancing on rails

Polarized variations and subquotients, for cusp realization.
Builds on the OAI.NumberTheory.Transcendence (*Arithmetic estimates*) and earlier work, particularly the
flag criteria and mixed Hodge APIs (OAI.NumberTheory.Transcendence.MumfordTate.H and OAI.NumberTheory.Transcendence.MumfordTate.Spec, IteratedPeriods.PeriodDiskLimits,
Groups.Hodge), subquotients (RSys), and their marriage e.g. in PeriodSystems.

* `Horizontal`, `Polar`, `IntegralVariation`: conditions on a `HodgeSystem` expressing
  holomorphic variation and Griffiths transversality, polarization
  at fixed weight, and polarized integral variation with arithmetic
  local system, respectively.
* `IsSub`, `SQ`: subspace, subquotient; `Extract` specifies a
  subquotient presentation.
* `Unwinds`, `Hidden`: extraction and subquotient as above, stable
  for an inertia operator on the ambient, with trivial induced action.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem

open Groups OAI.NumberTheory.Transcendence.MumfordTate.Spec Matrix Arith.Local

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

section Variation

variable (V : HodgeSystem p H n)

/-- Holomorphy of the flag and Griffiths transversality,
tested on holomorphic maps into the marking space. -/
def Horizontal : Prop :=
  ∀ ⦃E : Type⦄ [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (g : E → H.Mark) (x : E),
    ContinuousAt g x →
    (∀ a : H.A, AnalyticAt ℂ (fun y => H.loc (g y) a) x) →
    OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal (fun y => (V.fiber (g y)).F) x

/-- Rational polarization at weight `w`: concentrated weight filtration,
isometry on overlap of markings (so the pairing is flat), orthogonality
and positivity on each flag. No demand of arithmeticity of the pairing.
`B.Q` includes a phase so that `star v ⬝ᵥ B.Q *ᵥ v` is real. -/
structure Polar (w : ℤ) (B : Pairing n) : Prop where
  weight (x : H.Mark) (k : ℤ) : (V.fiber x).W k = if w ≤ k then ⊤ else ⊥
  rational : IsRationalPoint ℚ (Complex.I ^ w • B.Q)
  isom (x y e) : B.Isom ((V.shift x y e).val.map (algebraMap ℚ ℂ))
  anti (x : H.Mark) : IteratedPeriods.Antipodal B w (V.fiber x).F

/-- Polarized integral variation with compatible arithmetic
p-adic local system. Lattice: standard in the marking. -/
structure IntegralVariation (w : ℤ) : Prop where
  integral : V.Integral
  bettiIntegral : V.BettiIntegral
  horizontal : V.Horizontal
  polar : ∃ B, V.Polar w B

variable {V} {w : ℤ} {B : Pairing n}

lemma Horizontal.pull (h : V.Horizontal) (f : Pass J H) :
    (V.pull f).Horizontal := by
  intro E _ _ _ g x hc ha
  exact h (fun y => f.lift (g y)) x (f.lift.continuous.continuousAt.comp hc)
    (fun a => by
      simp only [Pass.loc_lift, Hom.pt_apply]
      exact ha _)

lemma Polar.pull (h : V.Polar w B) (f : Pass J H) :
    (V.pull f).Polar w B where
  weight x k := h.weight (f.lift x) k
  rational := h.rational
  isom _ _ e := h.isom _ _ (f.overlaps e)
  anti x := h.anti (f.lift x)

lemma IntegralVariation.pull (h : V.IntegralVariation w) (f : Pass J H) :
    (V.pull f).IntegralVariation w where
  integral := h.integral.pull f
  bettiIntegral := h.bettiIntegral.pull f
  horizontal := h.horizontal.pull f
  polar := h.polar.imp fun _ hB => hB.pull f

end Variation

variable (X : HodgeSystem p H m) (Y : HodgeSystem p H n)

/-- A rational subspace respecting MHS and both local systems.
Presented by its complexification; arithmetic stability tested in
ℂ via the field embedding `stdEmb p`. -/
structure IsSub (N : Submodule ℂ (m → ℂ)) : Prop where
  fiber (x : H.Mark) : (X.fiber x).IsSub N
  stable (x y r) : MatStable ((X.tr x y r).val.map (stdEmb p)) N

variable {k : Type} [DecidableEq k] [Fintype k]

/-- `X` as subquotient of `Y` via mono `i` and epi `q`. -/
def Extract (i : Matrix n k ℚ) (q : Matrix m k ℚ) : Prop :=
  ∃ (Z : HodgeSystem p H k) (a : Z.Map Y) (b : Z.Map X), a.Mono ∧ b.Epi ∧ a.β = i ∧ b.β = q

/-- `X` is a subquotient of `Y`. -/
def SQ : Prop :=
  ∃ (u : FI) (Z : HodgeSystem p H u) (a : Z.Map Y) (b : Z.Map X), a.Mono ∧ b.Epi

/-- `X` extractable from `Y` via `i` and `q` with inertia action
`T` on `Y` preserving the presentation, trivial on `X`. -/
structure Unwinds (T : GL n ℚ) (i : Matrix n k ℚ) (q : Matrix m k ℚ) : Prop where
  extract : X.Extract Y i q
  inertia : ∃ S : GL k ℚ, T.val * i = i * S.val ∧ q * S.val = q

/-- `X` has an extraction from `Y` with trivial induced inertia action. -/
def Hidden (T : GL n ℚ) : Prop :=
  ∃ (u : FI) (i : Matrix n u ℚ) (q : Matrix m u ℚ), X.Unwinds Y T i q

variable {X Y} {T : GL n ℚ} {i : Matrix n k ℚ} {q : Matrix m k ℚ}

lemma Extract.sq (h : X.Extract Y i q) : X.SQ Y := by
  obtain ⟨Z, a, b, ha, hb, -⟩ := h; exact ⟨.of k, Z, a, b, ha, hb⟩

lemma Unwinds.hidden (h : X.Unwinds Y T i q) : X.Hidden Y T :=
  ⟨.of k, i, q, h⟩

lemma Hidden.sq (h : X.Hidden Y T) : X.SQ Y := by
  obtain ⟨_, _, _, hu⟩ := h; exact hu.extract.sq

lemma Extract.unwinds (h : X.Extract Y i q) : X.Unwinds Y 1 i q :=
  ⟨h, 1, by simp⟩

lemma SQ.hidden (h : X.SQ Y) : X.Hidden Y 1 := by
  obtain ⟨_, Z, a, b, ha, hb⟩ := h
  exact (Extract.unwinds (X := X) (Y := Y) ⟨Z, a, b, ha, hb, rfl, rfl⟩).hidden

lemma IsSub.pull {N} (h : X.IsSub N) (f : Pass J H) : (X.pull f).IsSub N where
  fiber x := h.fiber (f.lift x)
  stable x y r := h.stable _ _ (f.sendLift x y r)

lemma Extract.pull (h : X.Extract Y i q) (f : Pass J H) :
    (X.pull f).Extract (Y.pull f) i q := by
  obtain ⟨Z, a, b, ha, hb, rfl, rfl⟩ := h
  exact ⟨Z.pull f, a.pull f, b.pull f, ha, hb, rfl, rfl⟩

lemma Unwinds.pull (h : X.Unwinds Y T i q) (f : Pass J H) :
    (X.pull f).Unwinds (Y.pull f) T i q :=
  ⟨h.extract.pull f, h.inertia⟩

lemma Hidden.pull (h : X.Hidden Y T) (f : Pass J H) :
    (X.pull f).Hidden (Y.pull f) T := by
  obtain ⟨_, _, _, hu⟩ := h
  exact (hu.pull f).hidden

lemma SQ.pull (h : X.SQ Y) (f : Pass J H) : (X.pull f).SQ (Y.pull f) :=
  (h.hidden.pull f).sq

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HodgeSystem
