module

public import OAI.NumberTheory.ShaAV.SF.Arch.Params
public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Arch.Interface

/- Modified from ShaFiniteness.Arch.Interface; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Jets OAI.NumberTheory.HeckeWeil.AR Function

open ParamV

namespace Jets.WorkshopV

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

def label (N : ℕ) [NeZero N] : D.S ⟶ᵢ fixed (Fin N) :=
  icomp (bucket N _) (hpGet W.probe)

variable {S : Square D.script} [FlagTheory.{1}] (t : Tape S) [t.Register]

def offset (N : ℕ) [NeZero N] := t.offset (W.label N) (tilt N)

end Jets.WorkshopV

namespace Arch

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : Square D.script}
    (t : Tape S) [t.Register] (m : Meter (F t.Cut)) (J : ArchKitV D.arena)
    {s : ℝ} (W : WorkshopV D s) {M : Type} (l : LayoutV u M)

/-- The seed flag, correlated with the address register. It approximately
absorbs shifts after adding an independent mark reading, and passes all
torsion tests, uniformly in their shift coefficients. -/
structure SeedV (Y : F t.Cut) : Prop where
  source : ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧
    Y = warp (t.act f) (m.eval z)
  recipe_Y (r) : t.Recipe m l.y.bits (cut Y r)
  fresh_Y (r) : t.Fresh W.port (cut Y r)
  size_Y : size Y ≤ 2
  correlation : 1 ≤ pair (clip Y (-C0) C0) (m.f u.base l.y)
  absorb {α : Type} (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.Γ) :
    let H := cadd Y (m.f u.base (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogV u
  testF (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (x : u.Γ) :
    dist (warp (t.act (W.testF J l β x)) Y)
      (m.act (l.shift (fun i => β i • x)) Y) ≤ fogV u

variable (N : ℕ) [NeZero N]

/-- Also an approximation of the clipped seed by a flag with small height;
this approximation passes all formal tests simultaneously up to tiny
(`P` scale) error after addition of the probe offset flag. -/
structure PreparedV (Y Z : F t.Cut) : Prop extends SeedV t m J W l Y where
  recipe_Z : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧ ∀ r, t.Recipe m I (cut Z r)
  fresh_Z (r) : t.Fresh W.port (cut Z r)
  simple : Simple Z
  cap : InCap (-C0) C0 Z
  close : dist Z (clip Y (-C0) C0) ≤ fogV u
  height : spread t.ht Z ≤ s * u.L ^ 4
  testO (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (axis : Fin u.dim) :
    let H := cadd Z (W.offset t N)
    dist (warp (t.act (W.testO J l i β axis)) H) H ≤ 1 / u.P ^ (8 * A)

end Arch

/-- Existence of prepared flags. See `ShaAV.SF.Arch.Proof`. -/
class ArchTheoryV [FlagTheory.{1}] : Prop where
  prepare {u : ParamV} {D : ActDataV u} {S : Square D.script}
    (t : Tape S) [t.Valid] (m : Meter (F t.Cut)) (J : ArchKitV D.arena)
    {s : ℝ} (W : WorkshopV D s) {M : Type} (l : LayoutV u M)
    (N : ℕ) [NeZero N] :
    t.Calibrated m → u.P ^ (100 * A) ≤ N →
      ∃ Y Z, Arch.PreparedV t m J W l N Y Z

end OAI.NumberTheory.ShaFiniteness
