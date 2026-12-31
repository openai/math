module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Vera
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Card

/-!
# Pins at contact
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter Anchor MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

section
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type} {v : I → Venue l (fun _ => a)}

/-- Compact port with center fixed once for each tag.
The good pins thus use a single lift at constant tags. -/
structure Fixed (d : b.Plaint v) : Prop where
  center : ∃ y : ∀ z, Banner.Days l a z, ∀ i, d.c i = some (y _)
  left : IsCompact (d.port.U : Set (Offset S.n F))
  right : IsCompact (d.port.V : Set (Offset S.n F))
  fare : ∃ q : ℚ × ℚ, d.q = ((q.1:ℝ),(q.2:ℝ))

structure Pin (l : S.Scope p) (a : S.QuakeShape) where
  port : Portico S
  left : IsCompact (port.U : Set (Offset S.n F))
  right : IsCompact (port.V : Set (Offset S.n F))
  y : ∀ z, Banner.Days l a z
  fare : ℚ × ℚ

abbrev Pin.toPlaint (x : Pin l a) : b.Plaint v where
  port := x.port
  q := (x.fare.1,x.fare.2)
  c _ := some (x.y _)

lemma Pin.fixed (x : Pin l a) : Fixed (x.toPlaint : b.Plaint v) :=
  ⟨⟨x.y,fun _ => rfl⟩,x.left,x.right,⟨x.fare,rfl⟩⟩

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  (o : Outpost B) {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {n : Cradle l a} {μ : ℝ}

/-- A list of pins priced at plaques simultaneously on the era range
given by a manifest. -/
def Pin.Covers (m : Manifest b n μ) (Ω : Plaque S) (r : ℝ) : Prop :=
  ∀ G : Finset (Subgroup l.J), (∀ K ∈ G, IsCompact (K : Set l.J)) →
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → Pin l a),
  (∀ i K, K ∈ G → Portico.Clear l K (x i).port) ∧
  ∀ {I : Type} {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {U : UFrame I} [U.CI],
    P.Equipped U m → P.Invests U μ →
      (∀ i, ((x i).toPlaint : b.Plaint (venues T)).Good U Ω) ∧
      r ≤ rk (Finset.univ.sup fun i => P.coupon U (x i).toPlaint) ∧
      ∀ W, Tendsto W U.f atTop →
        r ≤ rk (Finset.univ.sup fun i => P.couponW U W (x i).toPlaint)

variable (l)

/-- Uniform pin supply on tiny plaques. -/
def Pins : Prop :=
  ∀ {a : S.QuakeShape} {b : Banner l a} {n μ} (m : Manifest b n μ)
    (ε), 0 < ε → ∀ᶠ Ω in Mask.tiny, Pin.Covers o m Ω (budget (μ-ε) Ω)

/-- To earn the gift it suffices to earn good fixed coupons. -/
def Pinned : Prop :=
  ∀ {a : S.QuakeShape} {b : Banner l a} {I : Type}
    {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {U : UFrame I} [U.CI] {n μ},
    P.Credentials U n μ → P.Invests U μ →
    ∀ G : Finset (Subgroup l.J), (∀ K ∈ G, IsCompact (K : Set l.J)) →
    ∀ Ω k,
      (∀ d, d.Good U Ω → Fixed d → (∀ K ∈ G, Portico.Clear l K d.port) → P.coupon U d ≤ k) →
      P.gift U Ω ≤ k

def PinnedW : Prop :=
  ∀ {a : S.QuakeShape} {b : Banner l a} {I : Type}
    {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {U : UFrame I} [U.CI] {n μ},
    P.Credentials U n μ → P.Invests U μ →
    ∀ G : Finset (Subgroup l.J), (∀ K ∈ G, IsCompact (K : Set l.J)) →
    ∀ W, Tendsto W U.f atTop →
    ∀ Ω k,
      (∀ d, d.Good U Ω → Fixed d → (∀ K ∈ G, Portico.Clear l K d.port) → P.couponW U W d ≤ k) →
      P.giftW U W Ω ≤ k

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
