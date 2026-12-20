/- Changed for OAI.NumberTheory.EllipticRank: base moved to Foundation; new station holder. -/
module

public import OAI.NumberTheory.RankCircuits.Archive.Foundation
public import OAI.NumberTheory.RankCircuits.Rectangle.Port

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open Igneous NSA Growth ScaleSeq Square

set_option synthInstance.maxSize 4096

namespace Square

structure Shell (q : Params) where
  motor : Motor q
  liner : Liner true ⟨q,motor⟩
  printing : Printing (plain:=true) ⟨⟨q,motor⟩,liner⟩

abbrev Shell.plates {q} (s : Shell q) : Plates true :=
  ⟨⟨⟨q,s.motor⟩,s.liner⟩,s.printing⟩

structure Moor (t : Plates true) where
  pages : Pages t
  unit_eq : t.unit = 1
  discount : t.rate.val ≺ₐ[t.h.v] 1
  price_page : PricePage t
  anchor : Anchorage ⟨⟨t,pages⟩,unit_eq,discount,price_page⟩
  grid : GridAction t.toSheets

structure Dock (q : Params) where
  shell : Shell q
  moor : Moor shell.plates

abbrev Dock.station {q} (s : Dock q) : Station :=
  ⟨⟨⟨s.shell.plates,s.moor.pages⟩,s.moor.unit_eq,s.moor.discount,s.moor.price_page⟩,s.moor.anchor,s.moor.grid⟩

theorem Dock.ofStation {q : Params} (z : Station) (e : z.toParams = q) :
    ∃ s : Dock q, s.station = z := by
  subst q
  exact ⟨⟨⟨z.motor,z.liner,z.printing⟩,⟨z.pages,z.unit_eq,z.discount,z.price_page,z.anchor,z.grid⟩⟩, rfl⟩

end Square

/-- Archive for activation and torque, with station on prescribed parameters.
Additional availability for particular steps is kept separately. -/
structure Archive extends Filing where
  dock : Dock toFiling.params

namespace Archive

abbrev main (z : Archive) := z.dock.station

instance (z : Archive) : Pages z.main.toPlates := z.main.pages
instance (z : Archive) : PricePage z.main.toPlates := z.main.price_page
instance (z : Archive) : z.main.C.Compact := z.main.compact

instance : Camp.main.G.Pocket := by
  constructor
  have h : logHorizonCore ≤ hlog horizonH := by
    have l := horizonH_bounds
    standardize with l
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le l.1)).mpr l.1
  trop [logHorizonCore_pos, Slack_horizon_gap (i:=600000000) (by decide)]

instance (z : Archive) (g : Scale) [Fact (g < Camp.main.G)] :
    Arena.BoxCompact (z.main.C.views g) := z.main.box g

example (z : Archive) : Pages z.main.toPlates := inferInstance
example (z : Archive) : z.main.C.Compact := inferInstance
example (z : Archive) : z.main.G.Pocket := inferInstance

end Archive
end OAI.NumberTheory.RankCircuits
