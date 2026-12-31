module

public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesBook
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CapsuleBook

/-!
# Chords of early prices

A version just for the one ray needed; includes radial scaling.
In each slot, at positive times we have a native chart at weak
depths, with fixed reductions on both sides.
There is no multiple of the exchange tariff in the hypotheses.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Setback

open CategoryTheory.Langlands

open Filter FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

structure Weak (p : ℝ) (q : S.QuakeShape) (r : S.Reading) (z : S.clock.Osc → ℝ) : Prop where
  pos (i) : 0 < z i
  leg {i j} (h : q.prevails r i j) (k l) : z ⟨.inl j, l⟩ ≤ z ⟨.inl i, k⟩
  cut (i j k l) : z ⟨.inl j, l⟩ ≤ p * z ⟨.inl i, k⟩

structure ClearRay (U : UFrame I) {v : I → Venue l y} {k : ℕ} (X : Plinth v k)
    (z : S.clock.Osc → ℝ) : Prop where
  root : ∃ n, ∀ᶠ i in U.f, ∃ w ∈ X.root i, w.center.Tier n
  native : ∃ s, X.reading = fun _ ↦ s
  pos (i) : 0 < z i
  weak (t : ℝ) : 0 < t → Weak p (y k) X.reading (X.base + t • z)
  fixes (t : ℝ) : 0 < t → ∀ᶠ i in U.f, ∀ x ∈ X.root i, ∀ q ∈ x.shell (X.base + t • z), ∀ s,
    Scope.Quake.SameReduction (q.string s) (x.center.string s)

structure Chords (cov : ℝ → ℝ → Prop) : Prop where
  chord {s t a b h k : ℝ} : 0 < s → 0 < t → 0 ≤ a → 0 ≤ b → a + b = 1 →
    cov s h → cov t k → cov (a * s + b * t) (a * h + b * k)
  radial {s t j : ℝ} : 0 < s → s < t → cov t (t * j) → cov s (s * j)

def EarlyAPI [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    [Serre.Available.{0}] (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type} (U : UFrame I) (v : Viewport U), (∀ i, v.width i = 1) →
  ∀ {y} (r : Station I l y) (A : Badges), r.Valid U A →
  ∀ (B : Stand r.v A.slots) (z : S.Pegboard A.slots → ℝ),
    (∀ k, ClearRay U (B.atSlot k) (Function.curry z k)) →
  ∀ {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) → ∀ P,
    let c := r.capsule D (f.gears S.chassis) P A
    ∀ (hv : c.Valid U) (x), Chords fun t h ↦
      (c.book hv v).book.surface.Covers x (U.sees (B.jobs r A v.width (t • z))) (fun _ ↦ h)

end OAI.NumberTheory.Langlands.LatticeModifications.Setback
