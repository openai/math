module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Queen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI

/-!
# Reading calibrated saturation on incidence

Here for any roll with Flash, define what it means for
the calibration volume of a Column on X to be read through this model.

Read the price class at the rig as pulled from the two chamber prices,
read the volume there as a degree on the surge at the rig. This is
itself the oriented cycle with the special incidence identity; more
precisely, the push identity to incidence after layer change,
see `Flash.lens`. Not asserting computation of the resulting
lengths on the pushed side of such an identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
open AG Space PressureRoots

variable {R : Roster} {S : Shape R} {A : Ordnance S} {r : S.Rattle}
  {M : Model (Layer.plain S 1) A.T} {B : Ordnance r.dst} {m n : ℕ}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  (p : r.Roll A M B m n)

structure Engraving (u : S.Panel → ℝ) (v : r.dst.Panel → ℝ)
    (V : ℝ) (ν : A.D.Trace) (X : A.Rig) (c : Column X) : Prop where
  valid : X.M.skiff.Valid
  over : ∃ a : X.M.Map p.spool, a.layer.e = 1
  quote : ∃! L, p.Quote u v L
  line (a : X.M.Map p.spool) (ha : a.layer.e = 1) (L) (h : p.Quote u v L) :
    EPicR.pull a.special.gdMap L = c.L
  degree :
    V = c.σ * ((X.r.rate ν).cup.app X.M.special.gd X.M.special.map
      (List.replicate S.dim c.L) X.M.surge / S.dim.factorial)

set_option backward.isDefEq.respectTransparency.types false in
theorem engraving (u : S.Panel → ℝ) (v : r.dst.Panel → ℝ) (V : ℝ)
    (forge : A.Forge)
    (ν : A.D.Trace) (balanced : A.D.Balanced ν)
    (X : A.Rig) (c : Column X) (belt : c.C = (A.belt ν).crop X)
    (volume : V = ∑ i, c.mass 0 i)
    (over : ∃ a : X.M.Map p.spool, a.layer.e = 1)
    (q : ∃ L, p.Quote u v L ∧ ∀ a : X.M.Map p.spool,
      a.layer.e = 1 → EPicR.pull a.special.gdMap L = c.L) :
    p.Engraving u v V ν X c := by
  obtain ⟨L,h,g⟩ := q
  refine ⟨forge.skiff X, over, ⟨L,h,fun _ h' => h'.unique h⟩,
    fun a ha N k => k.unique h ▸ g a ha, ?_⟩
  have t := forge.minted balanced X
  rw [← belt] at t
  rw [volume]
  simp_rw [Column.mass_zero]
  rw [← Finset.mul_sum]
  simp_rw [Farm.Crop.load, t.dim]
  exact congrArg _ (t.yield (List.replicate S.dim c.L) (by simp))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll
