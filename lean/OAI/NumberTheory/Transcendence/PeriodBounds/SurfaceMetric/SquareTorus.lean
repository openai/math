module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.Arcs.T.SquareBridge
import OAI.NumberTheory.Transcendence.Shared.SL2

/-!
# Square torus witness via Arcs
-/
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Arcs.T.Square

public theorem Cross.of_prerequisites [Hull] : Cross := by
  have reg : Reg proj := by
    refine ⟨inferInstance, oq.surjective, cover, ?_⟩
    intro x y h
    refine ⟨⟨Homeomorph.addRight (y-x), ?_⟩, ?_⟩
    · intro z
      change proj (z + (y-x)) = proj z
      rw [map_add, map_sub, h, sub_self, add_zero]
    · change x + (y-x) = _
      abel
  have zero (γ : deck proj) : proj (γ.val 0) = 0 := (deck_act γ 0).trans (map_zero proj)
  have shift (γ : deck proj) : ⇑γ.val = fun z => z + γ.val 0 := by
    apply cover.eq_of_comp_eq γ.val.continuous (continuous_id.add continuous_const) _ 0
      (zero_add _).symm
    ext1 z
    change proj (γ.val z) = proj (z + γ.val 0)
    rw [deck_act γ, map_add, zero, add_zero]
  obtain ⟨charts, surf, hol⟩ := Hull.quotient_surface reg (fun γ => by
    rw [shift γ]
    exact contMDiff_id.add contMDiff_const)
  have period (z : ℂ) : proj z = 0 ↔ ∃ a b : ℤ, z = a + b * Complex.I := by
    simpa [lattice] using (lattice_iff 1 z).symm
  have cap : Nonempty (Cap X) :=
    ⟨{ X := X, ι := id, hol := contMDiff_id, embed := .id, finite := by simp }⟩
  refine ⟨⟨{
    S := X
    p := proj
    fleet := ⟨⟨hol, cover, oq.surjective⟩, cap, fun _ => inferInstance⟩
    periods := ?_
    periodic := ?_ }⟩⟩
  · intro γ
    obtain ⟨a, b, eq⟩ := (period _).mp (zero γ)
    exact ⟨a, b, fun z => (congrFun (shift γ) z).trans (by rw [eq, add_assoc])⟩
  · intro a b z
    rw [add_assoc, map_add, (period _).mpr ⟨a, b, rfl⟩, add_zero]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
