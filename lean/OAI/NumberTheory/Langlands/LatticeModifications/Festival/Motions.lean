module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage
public import OAI.NumberTheory.Langlands.Soloist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Sound

/-!
# Placing motions for the choir into a joint Jensen context
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Festival

open CategoryTheory.Langlands

open ArithmeticIntersections EN Arith Meters BLine
open scoped Ac

variable {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
    [HaveSys] [Coherent B.R] (f : Festival B T R) {p : Nat.Primes}
local notation "Ω" => Tilt p.val (Cp p.val)

def mark : Marking B :=
  f.screen.mark f.lift (Physical.stencil.multi R)

lemma in_mark [f.lift.Sound]
    (h : ∀ i, f.sky.reg (f.screen.sample (p := p) i))
    (S : Study Ω) (V : Set (BLine Ω))
    (e : (B.prime p).Eval) (w : PosReal)
    (D : ALab finiteKit) [Digit.PPower p.val D] (u : Ω → Digit.DShell p.val D)
    (hu : Digit.MovesOn S V u) :
    (fun z => f.lift.fiber 1 e (repeated ((f.choir e).model w |>.read D (u z)))) ∈
      f.mark p e S V (f.lift.row 1 (R w D.lab)) := by
  let run := f.screen.run f.lift 1
  have j : run.mark (Physical.stencil.multi R) ≤ f.mark :=
    le_iSup (fun t => (f.screen.run f.lift t).mark (Physical.stencil.multi R)) 1
  apply j p e S V
  have eq (z : Ω) :
      run.eval e (w,⟨D,u z⟩) =
        f.lift.fiber 1 e (repeated ((f.choir e).model w |>.read D (u z))) :=
    f.lift.eval 1 e _ (h (w,⟨D,u z⟩))
  rw [← funext eq]
  exact Stencil.Gen.mk (d := Physical.stencil.multi R) _
    (Stencil.Multi.mk w (A := D.lab)
       (fun z => Samples.Draw.mk (σ := Physical.samples) ⟨D,u z⟩) (Physical.Motion.mk D u hu))

variable [GenericKit.{0}]
    [NeutralTensor B.R] [SlopeTensor B.R] [(B.prime p).Central]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    (s : SkySample (B.prime p) C)

/-- To mark choir motions in a Jensen context, suffice to mark
the image of `f.mark`. Note: supply `h` via `Screen.Valid.reg`. -/
lemma motions [f.lift.Sound]
    (h : ∀ i, f.sky.reg (f.screen.sample (p := p) i))
    (S : Study Ω) (V : Set (BLine Ω))
    (g : Rack.Gens (FB.system C) Ω)
    (hg : ∀ (A : Row B.R.B) x, x ∈ f.mark p s.e S V A →
      Jensen.MarkOn (FB.system C) V g (fun z => s.emb (x z))) :
    (f.soloist s).vocal.Motions (f.choir s.e) S V g := by
  intro w D inst u hu active
  have m := hg _ _ (f.in_mark h S V s.e w D u hu)
  apply Eq.mp _ m
  congr 1
  funext z
  exact (active.row.asCell.symm_apply_apply _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Festival
