module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI

/-!
# The bare Skiff (no fibre)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Model

variable {R : Roster} {S : Shape R} {O : Layer S}
variable {T : Trait S} (M : Model O T)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

open Payload

/-- The ordinary Skiff of a Model. -/
abbrev skiff : M.farm.Skiff (bare R.k) :=
  ⟨M.map, toPt _⟩

/-- Ordinary readout: raw lines. -/
abbrev readout : M.skiff.Readout (bare.here S O.level) where
  map := M.farm.special.base
  actor := M.farm.special.baseMap
  base := rfl
  arr := rfl
  view := rfl

variable [BrookeAPI R]

lemma Valid.skiff_valid [ChartedAPI R.k] {M : Model O T}
    (h : M.Valid) (hl : 0 < O.level) (hf : M.farm.Fertile S.dim) :
    M.skiff.Valid := by
  let π : O.space ×ₛ (bare R.k).space ⟶ _ := Space.prod.fst
  let : IsIso π := ⟨Space.prod.lift (𝟙 _) (toPt _), rfl, rfl⟩
  exact {
    layer := h.layer
    high := hl
    payload := PierAPI.bare_valid
    param := rfl
    cart := pb.isPullback M.map O.spIncl
    proper := by
      rw [show M.skiff.pair = M.map ≫ inv π from (IsIso.eq_comp_inv π).mpr rfl]
      exact h.proper.comp (.of_isIso _)
    iso := IsoAbove.of_comp (g := π) h.iso (.of_isIso _ _)
    fertile := hf
  }

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
