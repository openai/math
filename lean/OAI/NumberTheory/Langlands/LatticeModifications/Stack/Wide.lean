module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Statement

/-!
# Recovery with design variation

Variant with the same menu (card, with prices scaled) and width threshold
as the direction varies and the polarization varies. `Wide` also gives the
estimate with reference forecast and pressure inflated a little; thus
also covers using that forecast with limiting pressure along convergent
designs.

This statement is meant to disambiguate “limiting configurations”; the
same result for *fixed* direction, uniformly over all designs with the
total-width and sigma bounds (not localized in polarization), is `Law`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}

variable {a : S.QuakeShape} {b : Banner l a}
variable {n : Bower l a} {m : Mode n} {Ω : Plaque S}

abbrev Speeds (S : FieldSetup F) := S.clock.Panel → ℝ

abbrev Polar (S : FieldSetup F) := S.clock.Panel → ℝ

def forecast (v : Speeds S) (h : Polar S) (j : ℝ) : ℝ :=
  S.clock.contact v (S.clock.signed h) j

def estimate (Ω : Plaque S) (σ t j c η : ℝ) (v : Speeds S)
    (h : Polar S) (P : ℝ) : ℝ :=
  σ * area Ω * forecast v h (j-c) -
    (σ * area Ω * t * (∫ x in (0:ℝ)..j, forecast v h x) - P) / (c*t) - η

def atSpeed (b : Banner l a) (v : Speeds S) (j : ℝ) : Banner l a :=
  { b with w := v, j := j }

/-- Reuse stalls and plaque movements without change, but test with
the new speeds and inflated fares. -/
def inflate (v : Speeds S) (J u : ℝ) {V : I → Venue l (fun _ => a)}
    (d : b.Plaint V) : (atSpeed b v J).Plaint V :=
  ⟨d.port, u • d.q, d.c⟩

abbrev Hue (S : FieldSetup F) := Polar S × ℝ

variable {μ : E → f.Single}

structure Report (e : Episode I l a) (k : Card b m Ω) (v : Speeds S) (J u : ℝ)
    (part : Partition b.x b.z e.X e.Y e.A)
    {r : Station I l (fun _ => a)}
    (D : Duet (atSpeed b v J) r e.X e.Y μ)
    (t j c η w δ : ℝ) (V : Set (Speeds S)) (H : Set (Hue S)) : Prop
    extends Displays (b := atSpeed b v J) (e := e) part D Ω t where
  actual : k.Play e.U (k.actual r.v)
  good {d : b.Plaint r.v} : d.Good e.U Ω → (inflate v J u d).Good e.U Ω
  recovery {ι : Type} [Fintype ι] {s : ι → b.Stall r.v} :
    k.Play e.U s → ∀ v' ∈ V, ∀ h ∈ H,
      Guarantee e.U (fees (atSpeed b v J) e r μ Ω t j)
        (D.bill (inflate v J u ∘ k.plaint s) e.A) w
        (fun P => estimate Ω h.2 t j c η v' h.1 (P + δ))

/-- Recovery in neighboring designs. The episode's own speeds still
obey strict direction conditions; asking lawfulness frequently includes
approach to a wall, with positive limiting speeds. -/
def Wide (μ : E → f.Single) (l : S.Scope p) (D : Daylight S) : Prop :=
  ∀ ⦃a⦄ ⦃b : Banner l a⦄ ⦃C r⦄,
    (∀ i, 0 < b.w i) →
    (∃ᶠ v in 𝓝 b.w, (atSpeed b v b.j).Law C r) →
    ∀ {n}, n.Supports b → ∀ (m : Mode n) (Ω : Plaque S)
    (G : Finset (Subgroup l.J)),
    (∀ K ∈ G, IsCompact (K : Set l.J)) →
    ∀ (M : ℝ) (h : Hue S) {j c t η : ℝ},
    0 < c → c < j → j < b.j → 0 < t → 0 < η →
    ∃ V ∈ 𝓝 b.w, ∃ H ∈ 𝓝 h, ∃ w > c*t, ∃ δ > 0, ∃ u : ℚ, 0 < (u : ℝ) ∧
      ∃ v₀ j₀, ∃ k : Card (atSpeed b v₀ j₀) m Ω, k.Spacious G ∧ Stable k ∧
        ∀ v ∈ V, (atSpeed b v b.j).Law C r →
        ∀ {I} (e : Episode I l a) (he : e.Valid (atSpeed b v b.j) C),
          Mild e → e.Thru (atSpeed b v b.j) C r D → e.total ≤ M
          → (S.clock.span e.polar,e.sigma) ∈ H →
          b.Timed m k.H e.U e.r.v →
          ∃ L : Duet (atSpeed b v b.j) e.r e.X e.Y μ,
            Report e k v b.j u he.partition L t j c η w δ V H

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
