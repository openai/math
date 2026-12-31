module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
public import OAI.NumberTheory.Langlands.Mask.Tiny

/-!
# Finite menus

A uniform version of the benefit of CM access. Under fixed
credential bounds a finite set of prompts, with rational fares,
suffices to occupy up to a small fraction of the area budget
(on sufficiently fine masks). Centers realizing the prompts
may vary.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter Anchor Link Tags.String

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

section
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

structure Manifest (b : Banner l a) (n : Cradle l a) (μ : ℝ) where
  support : n.Supports b
  L : Patch l
  fit : Fits b L μ
  d : ℝ
  pos : 0 < d
  K : Set S.clock.Color
  compact : IsCompact K
  M : ℝ


def Tender (b : Banner l a) (n : Cradle l a) (A : Cradle.auxShape S) : Prop :=
  ∃ δ > 0, Synch δ b.root (n.cm A (Cradle.residual _ _))

structure Prompt (b : Banner l a) (n : Cradle l a) (Ω : Plaque S) where
  port : Portico S
  reads : b.Reads port
  inside : port.Inside Ω
  aux : Cradle.auxShape S
  tender : Tender b n aux

structure Menu (b : Banner l a) (n : Cradle l a) (Ω : Plaque S) where
  H : ℝ
  pos : 0 < H
  prompts : Finset (Prompt b n Ω)
  grid : Finset (ℚ × ℚ)
  fits : ∀ q ∈ grid, Fare.Fits (q.1,q.2) b.j

namespace Menu

variable {b : Banner l a} {n : Cradle l a} {Ω : Plaque S}
  (M : Menu b n Ω) {I : Type} {v : I → Venue l (fun _ => a)}

abbrev Index := M.prompts × M.grid

abbrev plaint (c : M.prompts → b.Centers v) (i : M.Index) : b.Plaint v :=
  ⟨i.1.1.port,(i.2.1.1,i.2.1.2),c i.1⟩

def Answer (U : UFrame I) (c : M.prompts → b.Centers v) : Prop :=
  ∀ d, n.Reaches b U d.1.aux M.H (c d)

end Menu
end

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {T : I → Terrain l (fun _ => a)} {s : I → Shipment}

namespace Placard

variable (P : Placard o b T s) (U : UFrame I)
  {n : Cradle l a} {μ : ℝ}

def Equipped (m : Manifest b n μ) : Prop :=
  ∀ δ > 0, Across U fun V => ∃ r t, P.Stock V r t m.L m.d δ m.K m.M

lemma credentials_iff : P.Credentials U n μ ↔ ∃ m : Manifest b n μ, P.Equipped U m := by
  constructor
  · rintro ⟨s, L, f, d, dpos, K, hK, M, e⟩
    exact ⟨⟨s,L,f,d,dpos,K,hK,M⟩,e⟩
  · rintro ⟨m,e⟩
    exact ⟨m.support,m.L,m.fit,m.d,m.pos,m.K,m.compact,m.M,e⟩

end Placard

variable {n : Cradle l a} {μ : ℝ} {Ω : Plaque S}

variable (o) in
def Menu.Capacity (M : Menu b n Ω) (m : Manifest b n μ)
    (z : S.Timbre o.p) (r : ℝ) : Prop :=
  ∀ {I : Type} {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {P : Placard o b T s} {U : UFrame I} [U.CI],
    P.Equipped U m → P.Invests U μ →
    (∀ᶠ i in U.f, TagSynch M.H ((T i).venue.tag b.x) z) →
    ∀ {c}, M.Answer U c →
      (∀ i, (M.plaint c i).Good U Ω) ∧
      r ≤ rk (Finset.univ.sup fun i => P.coupon U (M.plaint c i)) ∧
      (∀ W, Tendsto W U.f atTop →
        r ≤ rk (Finset.univ.sup fun i => P.couponW U W (M.plaint c i)))

structure Vera (o : Outpost B) (l : S.Scope o.p) : Prop where
  menu {a : S.QuakeShape} {b : Banner l a} {n μ} (m : Manifest b n μ)
    {z : S.Timbre o.p} (shine : n.nest.Shines z)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ Ω in Mask.tiny, ∃ M : Menu b n Ω,
      M.Capacity o m z (budget (μ-ε) Ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
