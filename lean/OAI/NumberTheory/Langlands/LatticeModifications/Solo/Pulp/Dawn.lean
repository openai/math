module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Silver
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clinic

/-!
Authenticated joint stamps, at one scheduled deck. A variant of
`Silver`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Solo.Pulp

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray Filter
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S}

structure Dawn (p : Pulp W) (D : Daylight S) (r : Reservoir) (c : Census)
    {g : Rise p.l Unit} (P : Pantry g) (K : Set S.clock.Color)
    (f : Face) (j : ℕ) (v : S.FanMap)
    {M : Type} (A : Coffer g M) (s : Silverware p.seat M)
    {I : Type} {U : UFrame I} (d : Deck U) : Prop where
  countable : Countable M
  cut : (P.district D v).Cut A
  made (b w) : ∃ J : Finset (M × Lift), s.opal b w = J.sup fun m => s.stamp m b w
  gate : P.Gate r K p.t f j
  paid {u} : Berth p.t f u d →
    (P.district D v).Paid (o := p.out) d (fun _ => p.t) f j K
      (fun _ => s.opal.visit p.turn)
  endowed {u} : Berth p.t f u d →
    ∀ {N} {z : Gallery N}, (P.district D v).Shows (c.emblem p.l) z → ∀ n,
      KH.Endowed (o := p.out) D ((P.district D v).site z n) d (fun _ => p.t) f j (P.rate D K)
        (fun _ => s.opal.visit p.turn)
        (fun m => (A.mint m).fleck (fun _ => p.t) j)
        (fun m _ => (s.stamp m).visit p.turn) 3
  wax {u} : Berth p.t f u d →
    ∀ {x b A' n}, KH.Tier d f 0 x A' n → XP.Live f (P.rate D K) x b → 0 < b →
      ∀ m, KH.WaxYears (o := p.out) (w := KH.glyph d A') d (fun _ => p.t)
        ((A.mint m).fleck (fun _ => p.t) j) b
        (fun i => (s.stamp m).visit p.turn b (KH.glyph d A' i))
  waxOpen {u} : Berth p.t f u d →
    ∀ {b} {A' : I → Tokens}, (∀ᶠ i in U.f, A' i ⊆ (d.kit i).tokens ∧ (A' i).Plain) →
      OpenYear d f (P.rate D K) b (KH.glyph d A') → 0 < b →
      ∀ m, KH.WaxYears (o := p.out) (w := KH.glyph d A') d (fun _ => p.t)
        ((A.mint m).fleck (fun _ => p.t) j) b
        (fun i => (s.stamp m).visit p.turn b (KH.glyph d A' i))

end Solo.Pulp

end OAI.NumberTheory.Langlands.LatticeModifications
