module

public import OAI.NumberTheory.Langlands.LatticeModifications.Density
import OAI.NumberTheory.Langlands.LatticeModifications.LieClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Closure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open Filter _root_.Topology ArithmeticIntersections Arith

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [HaveSys] [LengthComplete B.R.G] (g : Festival B T R)
variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

theorem standard : (g.gears S.chassis).Standard S := by
  let := haveOkLie
  exact ⟨rfl,rfl,(HaveOkLie.law S).chart_ok⟩

variable {I : Type*} {U : UFrame I} {S g} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}

theorem unit_spec (hg : g.Calibrated p)
    {r : Station I l y} {A : Badges} {f : ℕ → Badge} (h : r.Valid U A)
    (hf : r.ActualFastest U A f) :
    let q := g.gears S.chassis
    Tendsto (fun i => r.finiteUnit q g.finiteSpeed A f i / r.unit q A i) U.f (𝓝 1) := by
  let := Compression.Closure.thermalAPI
  exact hg.finiteUnit h hf (g.standard S)

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
