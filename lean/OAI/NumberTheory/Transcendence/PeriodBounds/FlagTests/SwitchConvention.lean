module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Switches
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds

/-!
# Switch convention

`Bin` includes tagging at all sites in the sense of TensorArrays.Stamp,
which we make explicit here. See e.g. Stamp.exists_allAt,
also Conjecture.Cloud.Core, GHZ.Bin.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation TensorArrays
open GHZ (Bin)
open scoped Classical

/-- Use any full tagging; read scores off any one of its sites. -/
@[implicit_reducible]
def banner {m : Bool → PortLayout} (s : Stamp m)
    {w} (h : s.AllAt w)
    (y : ℝ) (hy : y ∈ w) : Bin (m false) (m true) where
  dst := s.portLayout
  inL := s.ink false
  inR := s.ink true
  injL := s.injective _
  injR := s.injective _
  localL := s.loc _
  localR := s.loc _
  y := y
  tag := fun x => decide (s.portLayout.net.coord y x ∈ Set.range
    (s.portLayout.net.coord y ∘ s.ink true))
  tagAt _ _ e := by beta_reduce; rw [s.portLayout.net.at_coord y _ _ e]
  tagL _ := decide_eq_false (fun ⟨_,e⟩ => Bool.false_ne_true
    (h.sep _ hy ((s.portLayout.net.coord_eq_iff y ..).mp e.symm)))
  tagR i := decide_eq_true ⟨i,rfl⟩

abbrev bins (m : Bool → PortLayout) :=
  banner (Stamp.book m) (Stamp.book_allAt m) 0 (PortLayout.zero_mem_tagSites _)

abbrev bundle (l r : PortLayout) : Bin l r :=
  bins (fun b => bif b then r else l)

lemma bins_sites (m : Bool → PortLayout) :
    (bins m).dst.sites.card ≤ (m false).sites.card + (m true).sites.card := by
  refine le_trans (Finset.card_le_card (PortLayout.sites_sigma_subset _)) ?_
  simpa [PortLayout.tagSites, add_comm] using
    Finset.card_biUnion_le (s := (Finset.univ : Finset Bool)) (t := fun b => (m b).sites)

lemma bins_rad (m : Bool → PortLayout) :
    (bins m).dst.rad ≤ max (m false).rad (m true).rad :=
  PortLayout.rad_sigma_le _ (by rintro (_|_); exact le_max_left ..; exact le_max_right ..)

/-- Default full tagging (also includes site 0). -/
@[implicit_reducible]
def Booth.banner {ι : Type} {m : ValuedScale ι} {X : Safe m}
    (x y : Track X) : Booth x y where
  bin _ := bundle ..
  rad := (x.rad.bothMax y.rad).of_le fun i => by
    rw [max_div_div_right (m.step_pos i).le]
    exact div_le_div_of_nonneg_right (bins_rad _) (m.step_pos i).le
  sites := (x.sites.add y.sites).of_le fun _ => bins_sites _

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
