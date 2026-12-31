module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Full
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Launch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.StampLoss
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Model
public import OAI.NumberTheory.Langlands.GField.Restrict
public import OAI.NumberTheory.Langlands.Matches
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.Base.Sector

/-!
# Sheet data: active requirements via the embedding at a sector, and
passive requirements via the inertia action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open ArithmeticIntersections Mixed WeightMonodromy.Lift
open scoped _root_.NumberField

variable {p : Nat.Primes} {K : GField}

/-- Active-sheet requirements. -/
structure Sheet (C : Crown p K.G) (i : K.G) (ι : K →+* Cp p) (π : 𝓞 K) (e : ℕ) :
    Prop where
  mem : i ∈ C.tips
  uniform : AinfOrder.Uniform (σ ι i) π e
  root (j) : j ∈ C.tips → C.root j = σ ι j π
  same (j) : j ∈ C.tips →
    AinfOrder.sheet p (σ ι i) 0 = AinfOrder.sheet p (σ ι j) 0

/-- Inertia translates of the base label, matching the marker readings. -/
def address (u : ClosureHom ℚ ℚ_[p]) (i : K.G) (g : inertia p) : K.G :=
  (K.proj (u.galMap g) * i⁻¹)⁻¹

/-- Compatibility with a model. -/
def Indexed (C : Crown p K.G) (u : ClosureHom ℚ ℚ_[p]) (i : K.G) (M : Model p) :
    Prop :=
  (∀ j, j ∈ C.tips ↔ ∃ g, address u i g = j) ∧
    ∀ g, C.root (address u i g) = (g : Gp p) • M.pi

def slack (p : Nat.Primes) (K : GField) :=
  (1 + (padicValNat p.val K.d : ℝ)) * logPrime p

structure SheetLight (C : Crown p K.G) : Prop where
  light : C.Light (slack p K)
  based : ∃ u i M, Indexed C u i M

class SheetAPI : Prop where
  sheet {B : Base} [B.Regular] [B.R.Full] (T : PlaceTower) {p : Nat.Primes} {K : GField}
    (v : (B.prime p).Eval) (i : K.G) :
    ∃ C ι π,
      B.Matches T v ι ∧ Sheet C i ι π ((B.sector p v K).ramIdx ℚ) ∧
      Matches C (bandKernel (B.sector p v K)) ∧ SheetLight C

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
