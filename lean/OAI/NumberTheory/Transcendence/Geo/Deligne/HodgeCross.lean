module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodCross
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge
public import OAI.NumberTheory.Transcendence.Geo.Log.LogPairing
public import OAI.NumberTheory.Transcendence.Geo.Log.CutPairing

/-! # The Hodge filtration is multiplicative -/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory

namespace OAI.NumberTheory.Transcendence

open DiffSpace

attribute [local irreducible]
  derived sections into
  derivedF sectionsF incF leF intoF incΓF leΓF
  cup sectionCup cupF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Geo.naivePairing Geo.Nunit Geo.logsPairing

variable {K : Type} [Field K]

namespace Geo

open Deligne

variable (K) (p q : ℤ)

attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SnPair.openF
attribute [local semireducible] dRF dRFScalar dR dRScalar dRinc dRcup
attribute [local implicit_reducible] dRF dRFScalar dR dRScalar

def dRFcup : Cx.PairingF (dRF K p) (dRF K q) (dRF K (p+q)) :=
  extendPair (logsPairing (cupF p q) K)

lemma dRFcup_bilinear : (dRFcup K p q).Bilinear K :=
  extendPair_bilinear (logsPairing_bilinear _ _)


lemma dRFcup_inc :
    (dRFcup K p q).Maps (dRcup K) (dRinc K p) (dRinc K q) (dRinc K (p+q)) :=
  extendPair_maps fun A => (LogCup_open K A).comp (logsPairing_map (cupF_inc p q) K A)

end Geo

namespace Cell

open Geo

variable {X Y : Cell (SchFT K)} {i j k p q : ℤ}

lemma crossD_mem_FD (h : i+j=k) {x y} (hx : x ∈ X.FD i p) (hy : y ∈ Y.FD j q) :
    crossD h x y ∈ (X ⊗ Y).FD k (p+q) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨_, (dRFcup_inc K p q).cross.cell.H h x y⟩

lemma crossB_mem_F [Comparison] {s : K →+* ℂ}
    (h : i+j=k) {x y} (hx : x ∈ X.F s i p) (hy : y ∈ Y.F s j q) :
    crossB (Sp.pt s) ℂ h x y ∈ (X ⊗ Y).F s k (p+q) := by
  let b := crossB (X := X) (Y := Y) (Sp.pt s) ℂ h
  let T := (X ⊗ Y).F s k (p+q)
  refine ((X.F_le_iff s i p (T.comap (b.flip y))).mpr ?_ hx)
  intro z hz
  refine ((Y.F_le_iff s j q (T.comap (b (X.period s i z)))).mpr ?_ hy)
  intro w hw
  change crossB _ _ h _ _ ∈ T
  rw [← period_crossD]
  exact period_mem_F _ _ _ (crossD_mem_FD h hz hw)

end Cell
end OAI.NumberTheory.Transcendence
