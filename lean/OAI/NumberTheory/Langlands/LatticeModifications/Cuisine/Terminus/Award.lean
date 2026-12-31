module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Desc

import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Normalized rates

For a pose (`q`,`b`), awarding rates tests three values relative
to meal length. This is a version of `Wage.Amount` tested through
the numeric invariants in lieu of assembly objects.

Across a bridge of stations, award of normalized rates goes in both
directions. In separate lemmas we relate it to testing actual amount.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

open Stereo

theorem steady_top (x : Lot K I) (t : Twin) (q : Qty) :
    Steady x t q (fun _ => ⊤) :=
  fun _ _ _ h => (Mor.push_top _).trans h.epic.range

theorem compares_top (B : Bight x y) (q : Qty) :
    Compares B q (fun _ => ⊤) (fun _ => ⊤) := by
  intro a w d c b i _ _
  rw [Paints, AF.sub_top, AF.sub_top]
  exact (Mor.push_top _).trans i.hom_epic.range

variable [GeneralizedBooleanAlgebra Z]

structure Award (x : Lot K I) (r : Recipe x.U x.v.lamp Z) (q : Qty) (b : ℚ)
    (S : Mark x) (ρ : Wage.Rates Z) : Prop where
  bare (Ω : Z) : TracksValue x r Ω q (fun _ => ⊤) (ρ.recipe q Ω)
  cut : Formula x q (fun a => rk (S a)) (ρ.cut q b)
  earn (Ω : Z) : TracksValue x r Ω q S (ρ.earn q b Ω)



variable {t : Twin} {q : Qty} {b : ℚ}
variable {r : Recipe x.U x.v.lamp Z} {r' : Recipe y.U y.v.lamp Z}
variable {wide : Qty → Prop} (X : Dock x t r wide) (Y : Dock y t r' wide)
variable {B : Bight x y} (G : Bridge B)
variable (pass : B.Pass wide r r') {S : Mark x} {T : Mark y}

include X in
omit [GeneralizedBooleanAlgebra Z] in
theorem Dock.regular_mark (h : wide q) (s : Steady x t q S) :
    Regular x q (fun a => rk (S a)) where
  small {a} e :=
    le_antisymm (((len _).sb_le (S a)).trans e.le) ((len _).nonneg (S a).obj)
  same v v' pos := by
    obtain ⟨i,w⟩ := X.moored h v v' pos
    rw [← s.current w]
    exact ((len _).sb_push_monic i.hom_monic _).symm

include X Y G pass in
theorem award_iff (ρ : Wage.Rates Z) (h : wide q)
    (s : Steady x t q S) (u : Steady y t q T) (p : Compares B q S T) :
    Award x r q b S ρ ↔ Award y r' q b T ρ := by
  have e₁ := formula_iff X.toGeo Y.toGeo G (X.white h) (X.regular_mark h s)
    (Y.regular_mark h u) (α := ρ.cut q b) (fun v _ l => (p v l).diagRk G.left G.right)
  have e₂ (Ω : Z) := tracksValue_iff X Y G pass Ω h (α := ρ.recipe q Ω)
    (steady_top _ _ _) (steady_top _ _ _) (compares_top _ _)
  have e₃ (Ω : Z) := tracksValue_iff X Y G pass Ω h (α := ρ.earn q b Ω) s u p
  exact ⟨fun a => ⟨fun z => (e₂ z).mp (a.bare z), e₁.mp a.cut,
      fun z => (e₃ z).mp (a.earn z)⟩,
    fun a => ⟨fun z => (e₂ z).mpr (a.bare z), e₁.mpr a.cut,
      fun z => (e₃ z).mpr (a.earn z)⟩⟩

/-- Award through all wage poses. -/
def Awarded (x : Lot K I) (w : Wage x.U x.v.lamp Z) (ρ : Wage.Rates Z) :=
  ∀ q b, w.pose q b → Award x w.recipe q b (w.cut q b) ρ

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
