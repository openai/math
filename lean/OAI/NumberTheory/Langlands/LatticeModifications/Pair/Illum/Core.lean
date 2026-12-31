module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.Stock.Inert
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Invitation
/-! # Uniform kit (core) -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open DG

section
variable {I : Type} [Serre.Available.{0}] [Db.Law]
variable (f : Starlight) (U : UFrame I) (F : Face) (m : f.records I) (c : Seal.Mode)

/-- Static and band conclusions. -/
structure Cinematic {f : Starlight} {U F m} {O : Objective (f.years I) U F m}
    (g : Focus O) : Prop extends Perspective g where
  lively : Lively g
  mount (e : Spool f U) : Nonempty (Mount e g)
  plays {e : Spool f U} (k : Mount e g) {a : O.Scope} (v : a.Open) (r : Lens g) :
    (k.hall r v).Plays

structure Daytime (s : ℕ → ℕ) : Prop where
  spool : Nonempty (Spool f U)
  routes : Routes (f.bare U F m c) (F.light s)
  find : Nonempty (StarFinder f U F m c)
  movie (b : StarFinder f U F m c) : Cinematic b.focus

structure Nighttime (t : XP.Narrow (f.years I)) (a : ℚ) (s : ℕ → ℕ) : Prop where
  routes : Routes (f.paid U F m c t a) (F.light s)
  find : Nonempty (MoonFinder f U F m c t a)
  movie (b : MoonFinder f U F m c t a) : Cinematic b.focus
  wax (b : MoonFinder f U F m c t a) : b.Wax
  duet {x v} : F.supports x → F.White v → ∀ b,
    Nonempty (Duet f U F m c t a (F.light s) x b v)

end

/-- Illumination (unary pairing), non-moving part. -/
class CoreLaw : Prop where
  day {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p s d F m} :
    f.W.Inert →
    (f.years I).Age U p s d F m →
    ∀ c, Daytime f U F m c s
  night {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p s F m} {t : XP.Narrow (f.years I)} {a} :
    f.W.Inert →
    t.Backed U F a m p s →
    ∀ c, Nighttime f U F m c t a s

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
