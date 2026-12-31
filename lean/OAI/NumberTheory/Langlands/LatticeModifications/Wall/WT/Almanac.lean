module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Face

/-!
# An almanac

Collect prescriptions for all geometries over a fixed roster. The
almanac is lawless data; laws apply in the one-slot case under the
appropriate validity criteria.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT
open AG Ordnance

structure Almanac (R : Roster) [BM (Space R.k)] [Biv (Space R.k)] where
  sign {S : Shape R} (A : Ordnance S) {σ : Type} [Finite σ] (d : Dial S σ)
    (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ) : Prescription A σ i

namespace Almanac

variable {R : Roster} {S : Shape R} [BM (Space R.k)] [Biv (Space R.k)]

/-- Laws for a single geometry across dials (chamber, no walls). -/
structure Good (p : Almanac R) (A : Ordnance S) : Prop where
  room {σ : Type} [Finite σ] (d : Dial S σ) (hd : d.Valid) (i : R.I) (j : ℕ) (e) :
    Chamber A d i j e (p.sign A d i j e)
  dial {σ τ : Type} [Finite σ] [Finite τ] (d : Dial S σ) (D : Dial S τ)
    (hd : d.Valid) (hD : D.Valid)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) (hf : d.Includes D f)
    (i : R.I) (j : ℕ) (e) {a} (x : Input S i a)
    {u v} (hu : p.sign A d i j e x u) (hv : p.sign A D i j e x v) :
    Duets A (A.alcove D) (.plain _ f) (.refl ..) .equal u v

end Almanac
end WT

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
