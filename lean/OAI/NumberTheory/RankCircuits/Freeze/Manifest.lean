module

public import OAI.NumberTheory.EllipticRank.FineBooth.Keepsake
public import OAI.NumberTheory.RankCircuits.Freeze.Flare
public import OAI.NumberTheory.RankCircuits.Freeze.Inset
public import OAI.NumberTheory.RankCircuits.Freeze.Dust
public import OAI.NumberTheory.RankCircuits.Freeze.Lobe
public import OAI.NumberTheory.RankCircuits.Backpost.Fulfill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails]
variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

set_option linter.unusedSectionVars false
variable [SQ.Passage]

namespace Cruise
variable (R : Cruise z)

@[trop_unfold] def within (X Y : (z.Pool s).Pt) :=
  (X.d Y).val ≺ (Q 2050)⁻¹

abbrev CargoFlag (z : Archive) := (z.main.X hiSlot).Flag

def Staged (p : Pano z) (X : CargoFlag z) :=
  VF.Ready z X ∧
    ∀ {s} (l : Low s), ∃ x,
      (z.Pool s).Projects ((z.main.poolHigh s hiSlot).map X) x ∧
      within x (R.fore l p)

/-- Anchor input for VF. -/
def Manifest :=
  ∃ X : Snapshot → CargoFlag z, Legal X ∧
    (∀ p, NS p → R.Staged (keepsake p) (X (snapfilm _ p))) ∧
    (∀ p : Dome z.E, NS p → highCost z (X (snapfilm _ (inset p))) ≤ₐ[2] Camp.main.G.res (2^z.E.r * p.charge)) ∧
    ∀ p : Dome z.E, NS p → p.Diagonal →
      highCost z (X (snapfilm _ (inset p))) ≤ₐ[2] Camp.main.G.res p.charge

abbrev Family (z : Archive) := Pano z → Output z

structure Arrived (Y : Family z) : Prop extends Presto R where
  placid : ∃ c, R.Placid low0_low c
  legal : Legal Y
  dawn {p} : NS p → Dawn (Y p)
  near {s : Slot} (l : Low s) {p} : NS p → within ((Y p).Poolpt s) (R.land l (keepsake p))
  rough {p : Dome z.E} : NS p → ∀ {x}, Wide x →
    sectionCost z x ((Y (inset p)).K x) ≤ₐ[2] Camp.main.G.res (2^z.E.r * p.charge)
  charge {p : Dome z.E} : NS p → p.Diagonal → ∀ {x}, Wide x →
    sectionCost z x ((Y (inset p)).K x) ≤ₐ[2] Camp.main.G.res p.charge

variable {R}

theorem Manifest.arrives [Producer] (m : R.Manifest) (h : R.Presto) {c}
    (f : R.Placid low0_low c) :
    ∃ Y, R.Arrived Y := by
  obtain ⟨X,u,a,k,n⟩ := m
  obtain ⟨Y,v,e⟩ := Producer.run z X u
  refine ⟨fun p => Y (snapfilm _ p),h,⟨_,f⟩,by legal,fun b => (e _ (a _ b).1).toDawn, ?_,?_,?_⟩
  · intro s l p b
    obtain ⟨r,pools⟩ := a p b
    obtain ⟨x,i,w⟩ := pools l
    have g : mist.Tiny (((Y (snapfilm _ p)).Poolpt s).d ((office z l).P x)).val :=
      (e _ r).pool_near l i r.box
    unfold land
    rtrop only [g,w,(office z l).d x (R.fore l (keepsake p)),
      ((Y (snapfilm _ p)).Poolpt s).d_triangle ((office z l).P x) ((office z l).P (R.fore l (keepsake p)))]
  · intro p b x xx
    rtrop only [(e _ (a _ (inset_ns b)).1).height xx,k p b]
  · intro p b d x xx
    rtrop only [(e _ (a _ (inset_ns b)).1).height xx,n p b d]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Cruise
