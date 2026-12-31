module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Assay
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Horizontal token: through every meal -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open DG Lab Filter Supply PIT Emission XP
open scoped Ac Topology

set_option backward.isDefEq.lazyProjDelta false


namespace Assay

open Cuisine

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {y : ℚ}
  (k : Assay t U F a m y)
  {p q : Batch (x.machine m).N}
  {w w' : Qty}

/-- Vault token to meal. -/
abbrev plate (h : Ok U m p) : IsoA (meal U (x.lamp m) p) (vault U m h) :=
  (step x U).totalIso _ h

lemma plate_rail (h : Ok U m p) (j : Ok U m q) (f : Tape (x.machine m) p q) :
    mealMap U (x.lamp m) f ≫ₐ (plate j).hom = (plate h).hom ≫ₐ rail h j f :=
  (step x U).totalMap_hom _ _ h j _

open Classical in
def token (_k : Assay t U F a m y) (p : Batch (x.machine m).N) : Sb (meal U (x.lamp m) p) :=
  if h : Ok U m p then (plate h).inv.push (cut t U F a m y h (Office.forms _ _))
  else ⊥

lemma token_eq (h : Ok U m p) :
    (plate h).hom.push (k.token p) = cut t U F a m y h (Office.forms _ _) := by
  rw [token,dite_eq_left h,← Mor.seq_push]; simp

variable (live : Live F a w y)
  (h : Swarm (m.station U F) w p)
include live h

lemma token_cost {c} (g : AtOre (m.station U F) p c) :
    (len _).sb (k.token p) = c * k.price w := by
  rw [← (len _).sb_push_monic (plate (k.ok h)).hom_monic, token_eq]
  exact k.grade live h g (k.forms h)

lemma token_sends (j : Swarm (m.station U F) w' q) (le : w ≤ w')
    (f : Tape (x.machine m) p q) :
    (mealMap U (x.lamp m) f).push (k.token p) ≤ k.token q := by
  apply (plate (k.ok j)).hom_monic.push_le_push.mp
  rw [token_eq, ← Mor.seq_push, plate_rail (k.ok h), Mor.seq_push, token_eq]
  exact k.sends live h j le (k.forms h) (k.forms j) f

lemma token_through (j : Swarm (m.station U F) w q)
    {c} (g : AtOre (m.station U F) p c) (g' : AtOre (m.station U F) q c)
    (f : Tape (x.machine m) p q)
    (mono : (mealMap U (x.lamp m) f).Monic) :
    (mealMap U (x.lamp m) f).push (k.token p) = k.token q := by
  apply (len_faithful _).sb_eq (k.token_sends live h j le_rfl f)
  rw [Length.sb_push_monic _ mono, k.token_cost live h g, k.token_cost live j g']

end Assay
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
