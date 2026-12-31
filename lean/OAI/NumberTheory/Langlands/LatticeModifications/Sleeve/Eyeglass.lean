module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Wash
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Ray

/-!
# Neutral vault mirror from quest-ray optics
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {U : UFrame I} {p q : Lamps M} {c : Curtain p q}

omit [Serre.Available.{0}] in
abbrev washGlass (g : Quest.Glass U c) : Wash U p q := ⟨c,g.down,g.clear,g.fac⟩

variable {g : Quest.Glass U c} {v : Vault p} {a : Batch M.N}


lemma mirror_ray (r : Quest.Ray g v a) :
    (washGlass g).Mirror r.fits v r.good r.iso.inv := by
  let w := washGlass g
  have sq := r.optic.square
  unfold Quest.Glass.slit at sq
  rw [g.down.bridge.exact.sq_epi] at sq
  intro x y hx
  refine Sq.refl_has.mpr ?_
  have t := Sq.epi_has.mp (sq hx)
  apply (w.shift a).hom_monic
  erw [← Mor.seq_apply,w.copy_shift r.fits]
  erw [Mor.seq_apply]
  erw [Mor.seq_apply] at t
  exact t
