module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Paper.Sketch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cinema

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance
open scoped Film.DepthModule

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
    [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]

namespace Wall.Ordnance.ChartBook.Stand.Cinema

variable {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {n : Seal.Mode} {D : ℕ} {a : b.Stand P}
    (h : a.Cinema n D)
    {X : A.Rig} (g : b.shelf.Active X)

/-- Redemption of a bundle on an earlier section, via collapse of sketches.
Full earnings pointer for any eligible bundle assertion.
-/
theorem collapse_sketch {Y Z} (u : (a.book X).Pull n Y Z)
    {x} (hx : x ∈ boxOffice (b.q X)) :
    Tendsto (fun i => watch (b.q X).dir.old
      ((parchment (h.equipped g) (Z i)).sketch x))
        UFrame.omega.f (𝓝 ((h.matinee_valid Y).kiosk g x)) := by
  induction hx using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨s,k,rfl⟩ := e
    simp_rw [Paper.sketch_chip _ k,Matinee.Valid.chip_kiosk]
    exact (h.booth g).collapse u k
  | zero => simp_rw [Paper.sketch_zero,map_zero]; exact tendsto_const_nhds
  | add _ _ a b c d => simp_rw [Paper.sketch_add _ a b,map_add]; exact c.add d
  | smul c _ a d => simp_rw [Paper.sketch_smul _ _ a,map_smul]; exact tendsto_const_nhds.smul d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Cinema
