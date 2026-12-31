module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Album
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Silence
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.LatticeModifications.WageMoor
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.Topology.Langlands.CompactOpen

/-!
# Anchored readings survive a small compact open

For each anchor level, small enough J elements move all centers
at that level negligibly. Used to preserve the tier when selecting
label representatives.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Topology.Langlands

open PressureRoots
open _root_.OAI.NumberTheory.Langlands.Witt Gauge Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

public theorem postcardsPreserves (l : S.Scope p) (n : ℕ) :
    ∃ K, Preserves l n K := by
  have := haveLocale
  have u : ∀ᶠ j : l.J in 𝓝 1, j ∈ J.unit _ _ _ _ :=
    J.Valid.co.isOpen.mem_nhds (Subgroup.one_mem _)
  obtain ⟨K, co, h⟩ := exists_isCO_le (u.and (l.field.stable_anchors ((n:ℝ)+1)⁻¹ n))
  refine ⟨K, co, ?_, ?_⟩
  · intro j hj q s x hx
    simpa only [add_zero] using l.shift_bounded (J.mem_unit.mp (h hj).1) hx
  · intro j hj q s x _ hx
    exact ⟨fun i => (h hj).2 _ (hx.1 i), hx.2⟩

public theorem postcardsClosed (l : S.Scope p) : Postcards l := by
  have := haveLocale
  exact postcards l.geometry_OK (postcardsPreserves l)

end OAI.NumberTheory.Langlands.LatticeModifications
