module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe
public import OAI.NumberTheory.Langlands.EN.ReadingDefs
public import OAI.NumberTheory.Langlands.EN.TensPi

/-!
# Specification: narrowing and coarsening

Paper 4, §36, thermal inputs, per worker row. All relations
needed for chaining the two heaters on a single thermometer tile.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
namespace Narrow
open Compression EN ArithmeticIntersections.Meters Real

variable (t : Tuner) (ι : Type) [Fintype ι] (s : ℝ) (m : Micro)

def fine (finer : Bool) : Msg ι Unit m.msgLab where
  σ _ := if finer then m.finerBlur else m.ordinaryBlur
  smooth := none
  m i := (t.base m ι i.2, ())

abbrev letter := Ink.label t ι s

abbrev Gate (R P : Lab finiteKit) :=
  Lab.Gate (m.equip ι) (((letter t ι s).prod R).prod P)

variable {t ι s m} [DecidableEq ι]
variable {p : Nat.Primes} {H : Geo finiteKit}

def input (t : Tuner) (m : Micro) (finer : Bool) (M : PhysicalModel p H)
    (T : Traj p ι) (d : ℝ) : State H (m.equip ι) :=
  played M (fine t ι m finer) T.Λ T.M d ⊗ₑ
    tensPi (.fpi _) fun j => (m.box ι j).thermal H d

variable {R P : Lab finiteKit}

/-- Works: player-uniform recoding. First heat the pad P, with
reading zero to high accuracy. Then heat the letter register, with
reading calibrated. The warm working register is the activated coarse
experiment up to translation by temperature. -/
def Works (g : Gate t ι s m R P) (finer : Bool) (k : ℕ) : Prop :=
  ∀ {p : Nat.Primes} {H : Geo finiteKit} {M : PhysicalModel p H} {w : ℝ}, Player M w →
    ∀ T : Traj p ι, T.Sane → T.Bounded (body s) →
    ∃ (mid : Tits (State H ((letter t ι s).prod R)))
      (rest : Tits (State H R)), ∀ {d : ℝ}, 0 ≤ d →
    let z := Ink.msg t ι s k
    let x := push g (input t m finer M T d)
    let y := mid.ray 0 d
    let l := played M z T.Λ T.M d
    let c := z.weight + Fintype.card ι * cLen H w
    |entropy (.snd ..) x| ≤ w * d * m.M⁻¹ ∧
    dist (heat (.snd ..) x d) (y ⊗ₑ anchor H P d) ≤ √w * d * m.M⁻¹ ∧
    |entropy (.fst ..) y + w * d * c| ≤ w * d * (pot s 0.225)⁻¹ ∧
    dist (heat (.fst ..) y d) (warm l d ⊗ₑ rest.ray 0 d) ≤ √w * d * (pot s 0.225)⁻¹

end Narrow

class NarrowAPI : Prop where
  eventually (t : Tuner) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∀ᶠ s : ℝ in Filter.atTop, ∀ (m : Micro), Budget m s →
      ∀ (finer : Bool) (k : ℕ), k ≤ s ^ (0.25 : ℝ) →
      ∃ (R P : Lab finiteKit) (g : Narrow.Gate t ι s m R P),
        Narrow.Works g finer k

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
