module
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
public import OAI.NumberTheory.Langlands.CatExact

/-! # Invertible payment links -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT LongBridge Filter
open _root_.CategoryTheory
open scoped Ac

variable [Serre.Available.{0}]
variable {I : Type} {M : Machine I} {p : Lamps M}
variable {a b c d : Batch M.N} {U : UFrame I}
variable {v w x y : Vault p}

abbrev Gleams (v : Vault p) (U : UFrame I) (a : Batch M.N) :=
  (v.ports a).Good U

structure Flint (v w : Vault p) (U : UFrame I) (f : Tape M a b) : Prop where
  invertible : (wireMap U p f).IsIso
  matchCut (k) : (wireMap U p f).push (v.cut U a k) = w.cut U b k

variable {f : Tape M a b}

theorem flashes (hv : Gleams v U a) (hw : Gleams w U b) (e : v.Earns w U f) :
    hv.sq.Square hw.sq (wireMap U p f)
      ((light U _).map (v.map w U f)) :=
  hv.square hw (f.map p) (e false) (e true)

namespace Flint
variable (m : Flint v w U f)
include m

theorem earns : v.Earns w U f := fun k => (m.matchCut k).le
theorem bright (hv : Gleams v U a) (hw : Gleams w U b) :
    (v.map w U f).IsIso := by
  apply (light_sat U (bulbs p)).faithful.of_map_isIso
  have h := flashes hv hw m.earns
  rw [Mor.isIso_iff, h.monic_iff, h.epic_iff, hv.sq_hi, hw.sq_hi, hv.sq_lo, hw.sq_lo]
  constructor
  · change (wireMap U p f).pull (w.cut U b true) ⊓ _ = _
    rw [← m.matchCut, m.invertible.monic.pull_push]
    exact inf_of_le_left hv.incl
  · change (wireMap U p f).push (v.cut U a false) ⊔ _ = _
    rw [m.matchCut]
    exact sup_of_le_left hw.incl

@[expose] def coin (hv : Gleams v U a) (hw : Gleams w U b) :
    v.cash U a ≅ w.cash U b :=
  (m.bright hv hw).iso.cat

end Flint
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
