module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Pantry.Taffy
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Clinic

/-!
A through-gallery receipt with minted stamps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Wall Filigree Solo Moray
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {R : Type}

structure Silverware (s : Seat W) (M : Type) where
  opal : W.bg.Opals S s.sys
  stamp : M × Lift → W.bg.Opals S s.sys

structure Pulp.Silver (p : Pulp W) (D : Daylight S) (r : Reservoir) (c : Census)
    {g : Rise p.l Unit} (P : Pantry g) (K : Set S.clock.Color)
    (f : Face) (j : ℕ) (v : S.FanMap)
    {M : Type} (A : Coffer g M) (s : Silverware p.seat M) : Prop where
  countable : Countable M
  cut : (P.district D v).Cut A
  made (b w) : ∃ J : Finset (M × Lift), s.opal b w = J.sup fun m => s.stamp m b w
  punch : p.Punch D r P K f j v s.opal
  endowed {I} {U : UFrame I} {u} {d : Deck U} : Berth p.t f u d →
    ∀ {N} {z : Gallery N}, (P.district D v).Shows (c.emblem p.l) z → ∀ n,
      KH.Endowed (o := p.out) D ((P.district D v).site z n) d (fun _ => p.t) f j (P.rate D K)
        (fun _ => s.opal.visit p.turn)
        (fun m => (A.mint m).fleck (fun _ => p.t) j)
        (fun m _ => (s.stamp m).visit p.turn) 3
  wax {I} {U : UFrame I} {u} {d : Deck U} : Berth p.t f u d →
    ∀ {x b A' n}, KH.Tier d f 0 x A' n → XP.Live f (P.rate D K) x b → 0 < b →
      ∀ m, KH.WaxYears (o := p.out) (w := KH.glyph d A') d (fun _ => p.t)
        ((A.mint m).fleck (fun _ => p.t) j) b
        (fun i => (s.stamp m).visit p.turn b (KH.glyph d A' i))

theorem Pulp.Silver.gum {p : Pulp W} {g : Rise p.l Unit} {P : Pantry g} {D r c K f j v}
    {M} {A : Coffer g M} {s} (h : p.Silver D r c P K f j v A s) :
    P.Gum (o := p.out) D K p.t f j v p.turn :=
  ⟨_,h.countable,_,s.stamp,h.cut,h.wax⟩

/-- Strengthened silverware receipt: mint stamps on open years (e.g.,
to use at loose widths with a margin on the aperture). -/
structure Pulp.Polish (p : Pulp W) (D : Daylight S) (r : Reservoir) (c : Census)
    {g : Rise p.l Unit} (P : Pantry g) (K : Set S.clock.Color)
    (f : Face) (j : ℕ) (v : S.FanMap)
    {M : Type} (A : Coffer g M) (s : Silverware p.seat M) : Prop where
  silver : p.Silver D r c P K f j v A s
  wide {I} {U : UFrame I} {u} {d : Deck U} : Berth p.t f u d →
    ∀ {b w}, OpenYear d f (P.rate D K) b w → 0 < b →
      ∀ m, KH.WaxYears (o := p.out) (w := w) d (fun _ => p.t)
        ((A.mint m).fleck (fun _ => p.t) j) b
        (fun i => (s.stamp m).visit p.turn b (w i))

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
