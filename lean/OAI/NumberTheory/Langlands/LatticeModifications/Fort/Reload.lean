module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fort.Magazine
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear

/-!
# Stocking magazines from clearance

This finishes the backwards stock interface. Static terrain; no album needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fort

open Filter Wall Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Author Filigree Moray

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}

/-- Choice of magazine from a pantry. -/
abbrev cache (P : Pantry g) {d : Diadem g} (k : Crown d)
    (v : S.FanMap) (z : P.L.Seal) : Magazine g :=
  ⟨d, k, P.L.weave, z, v.coin l⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] {B : Backdrop} {m : Actual B p}
  {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pantry g} {K : Set S.clock.Color}
  {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {G : Face} {j : ℕ} {v : S.FanMap}
  {op : KH.Ribbon m.outpost S}
  {d : Diadem g} {k : Crown d} {z : P.L.Seal}

theorem stocked
    (h : P.Clear D r K t G j v op) (w : Moray.Fuel D r c m.outpost l)
    (cut : Cutglass d) (ok : c.accept k) (az : P.L.Aligned v z)
    {a} (lt : a < P.rate D K) :
    (cache P k v z).Stocked D c t G (beta g) op a where
  accept := ok
  fits := cut.fits
  region i hi _ hv :=
    (h.toGate.room D).ink _ (h.colors i hi) _ <|
      Set.Icc_subset_Icc_right (by
        exact_mod_cast show a ≤ 8 * P.rate D K by linarith [P.rate_pos D K]) hv
  trade n := h.valid.weave.trade d.A z n cut.usable k.epoch
  site n := by
    refine ⟨P.site k v z n, rfl, rfl, ?_⟩
    intro I U deck f fit under cover b hb
    exact h.vested w ⟨under.covered cover, fit, under, cover⟩ cut ok az n
      ⟨hb.1, hb.2.trans_lt lt⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fort
