module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.View

/-!
# Properties of the Era with no sensor assumptions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticShtukas Dawnfold Slot Legation
open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {X W : WireSys B.N}

structure Style.Sky (s : Style S) (l : S.Scope p) (f : Face) (x : Col → S.clock.Color) :
    Prop where
  near : Terrain.Fits f (s.near l x)
  lag k : Terrain.Fits f (s.lag l x k)
  mist : Terrain.Fits f (s.mist l x)
  climate : Terrain.Climate Night f (s.lag l x) (s.mist l x)
  shines : (s.nest l).Shines (s.fog p)
  synch (d : ℝ) : ∀ᶠ k in Night.f, TagSynch d (s.wind p k) (s.fog p)

namespace View

variable (v : View S X W) (r : Rower S X W) (f : Face) (x : Col → S.clock.Color)

structure Sailing : Prop extends v.style.Sky r.l f x where
  ready : v.style.Ready r.l
  floats {I} (i : I) : (r.pool v.style x I).Floats i
  docked {I} (i : I) :
    (r.pool v.style x I).Docked (X := fun _ => X) (fun _ => v.tie) (r.row v.style x).run i
  raises {I} (U : UFrame I) : ∃ dc > 0, (r.pool v.style x I).Raises U dc
  raises_zero {I} (U : UFrame I) : (r.pool v.style x I).Raises U 0
  polar {I} (U : UFrame I) : (r.camp x ready I).Polar U f
  fitting {I} (U : UFrame I) :
    let z := (r.pool v.style x I).far
    Terrain.Fitting (z.during U) f z.site
end View


class Vesper : Prop where
  shines {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {s : Style S} :
    s.Ready l → (s.nest l).Shines (s.fog p)
  sky {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
      {l : S.Scope p} {s : Style S} {f x} :
    s.Ready l → s.Clear p f x → s.Sky l f x
  sailing {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
      {X W : WireSys B.N} {v : View S X W} {r : Rower S X W} {f x} :
    v.Drives r → v.style.Clear r.o.p f x → v.Sailing r f x
  shares {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      (s : Style S) {p q : Nat.Primes} (l : S.Scope p) (m : S.Scope q)
      (ban : Finset Nat.Primes) {I : Type} (U : UFrame I) :
    s.maple.Shares ban U.f (s.rig l I) (s.rig m I)

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
