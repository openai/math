module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Disc
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Marker
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground

/-!
# Square marker box
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve TopologicalSpace CompactlySupported

@[expose] public section

structure Bay (G : Ground) where
  U : Set G.Z
  isOpen : IsOpen U
  S : Set G.Z
  compact : IsCompact S
  subset : S ⊆ U
  C : Compacts G.Pt

namespace Bay

variable {G : Ground} (w : Bay G)

abbrev perm := Permission.pair w.U w.isOpen
abbrev Bill := w.perm.Dvs G.Pt
abbrev Disc := Align.Disc w.S

def support : w.perm.Support G.Pt
  | .unary _ => ⟨w.C, Set.subset_univ _⟩
  | .graph _ => ⟨⟨_,w.compact⟩,w.subset⟩

def ink (a : w.Disc) : CcOn w.U :=
  ⟨a.cc, CcOn.mem_iff.mpr (by rw [a.supp]; exact a.fits.trans w.subset)⟩

def graph (a : w.Disc) : w.Bill :=
  w.perm.graph G.Pt PairIdx.two (w.ink a)

abbrev unary (i : Fin 2) := w.perm.unary G.Pt i

variable [Pattern.CylRules G.K]
@[simp] lemma ink_zero : w.ink 0 = 0 := Subtype.ext rfl
@[simp] lemma graph_zero : w.graph 0 = 0 := by rw [graph,ink_zero,map_zero]

end Bay

end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
