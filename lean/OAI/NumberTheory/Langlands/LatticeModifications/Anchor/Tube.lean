module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Wobble
public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth
public import OAI.NumberTheory.Langlands.LatticeModifications.Tilt
public import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales

/-!
# Interpolation for fees supported on tubes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open Filter _root_.Topology

namespace Anchor

variable {r : Station I l y} {A : Badges} {U : UFrame I}

def HomeLimit (f : ∀ i, r.poses A i → ℝ) (F : U.Sky (r.poses A) → ℝ) : Prop :=
  ∀ x ∈ r.Home U A, Tendsto (fun p => f p.1 p.2) x.f (𝓝 (F x))

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

structure TubeRules (c : Capsule C (r.poses A)) (hc : c.Valid U) (v : Viewport U) : Prop where
  chord {z : A.slots} {w T k} {g : ∀ i, ℝ → r.poses A i → ℝ}
    {fee : ℝ → U.Sky (r.poses A) → ℝ}
    (neutral : Neutral l.perm ((y z).profile false).word)
    (ordinary : (y z).Ordinary)
    (native : S.clock.Native p ((y z).order false) w)
    (tube : ∀ᶠ i in U.f, Bay.Tube z w T k (v.width i) (g i))
    (limit : ∀ t ∈ Set.Icc 0 T, HomeLimit (fun i => g i t) (fee t))
    {r₀ t s : ℝ} (h₀ : 0 ≤ r₀) (h₁ : r₀ < t) (h₂ : t < s) (h₃ : s ≤ T)
    {h : ℝ} (hh : 0 ≤ h) {a} :
      (c.book hc v).book.surface.Covers a (r.Home U A) (fee r₀) →
      (c.book hc v).book.surface.Covers a (r.Home U A) (fun x => fee s x - h) →
      (c.book hc v).book.surface.Covers a (r.Home U A) (fun x => fee t x - (t-r₀)/(s-r₀)*h)
  beats {f g F G} (hf : HomeLimit f F) (hg : HomeLimit g G)
    (beat : ∀ n, ∃ m, ∀ᶠ i in U.f, ∀ P, r.Quay A n i P →
      ∃ Q j, P.Tilt Q j ∧ r.Quay A m i Q ∧ g i P ≤ f i Q)
    {a} :
      (c.book hc v).book.surface.Covers a (r.Home U A) F →
      (c.book hc v).book.surface.Covers a (r.Home U A) G

end Anchor

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anchor

open Filter

class TubeChordAPI : Prop where
  tubeRules {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
    {y : ℕ → S.QuakeShape} {I : Type}
    {r : Station I l y} {A : Badges} {U : UFrame I} [U.CI]
    [GenericKit.{0}] {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LengthComplete (C i)] [Serre.Available.{0}]
    {c : Capsule C (r.poses A)} {hc : c.Valid U} {v : Viewport U}
    (hv : ∃ b > 0, ∀ᶠ i in U.f, b ≤ v.width i)
    (hs : c.Square)
    {votes} (gales : r.Climate U A c (r.AllowsMark A) votes) :
      TubeRules c hc v

end OAI.NumberTheory.Langlands.LatticeModifications.Anchor
