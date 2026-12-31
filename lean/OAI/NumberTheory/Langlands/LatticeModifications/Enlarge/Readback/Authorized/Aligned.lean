module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Readback
public import OAI.NumberTheory.Langlands.LatticeModifications.EyeYear.Path

/-!
# Official packets: alternate seeds

Criterion at a different seed of the same width and rank, simultaneously
for different plaques/orders. Use a single seed identification carrying
vanishing records across all of them; still use viewer frames for tests
at that seed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory _root_.Filter DG Emission Oriel WhFull Wage
open Licence

-- Keep large parameters folded.
set_option backward.isDefEq.lazyProjDelta false

open EyeYear

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  {P : Bonus.Port K T} {c : Seal.Mode}
  {m : Mail (P.x.venue P.U c P.F P.m)} {r : Reader P c}
  {a : Readback m r} {w v : Word P} {γ : r.root ≅ gen P c w}

theorem Readback.Authorized.aligned [Atlas] [AwardLaw]
    (h : a.Authorized w γ) (hc : c.up)
    {i : gen P c v ≅ gen P c w} (path : SeedPath i)
    {t : XP.Narrow P.x} {ρ y : ℚ}
    {b s z} (hb : t.Backed P.U P.F ρ P.m b s)
    {A : Wage.room P c} {f : A ⟶ gen P c v}
    (hf : Wh t P.U P.F ρ P.m c z v y f) :
    a.Reading t ρ y (m.send.h.map f ≫ (m.send.h.mapIso (i ≪≫ γ.symm)).hom) := by
  rw [Functor.mapIso_hom,← Functor.map_comp]
  apply h.reading (z := z) hb
  rw [Iso.trans_hom,Category.assoc,Category.assoc,
    Iso.symm_hom,Iso.inv_hom_id,Category.comp_id]
  exact (path.wh_iff hc (Atlas.paid hb) f).mpr hf

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
