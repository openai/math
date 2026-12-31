module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Garnish
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Zenith
import OAI.NumberTheory.Langlands.RawPP.Hom.HomFinset

/-!
# Escort using common wire stamps, and change of ribbon
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Inspector

open Filter Supply KH Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [Serre.Available.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {W : WireSys B.N}
  {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I} {g : Rise l Unit}
  {t : Terrain l y} {f : Face} {j : ℕ}
  {d : Deck U} {a : District g} {q : ℚ}

/-- The stamps (authenticated as coffer point jobs) really cover the opal,
before specialization. -/
theorem Garnish.cofferEscort {e : W.Emb o.sys} {opal : B.Opals S W}
    (h : Garnish d t f j a q (opal.visit e))
    {M : Type} {p : Coffer g M} (cut : a.Cut p)
    {stamp : M × Lift → B.Opals S W}
    (wax : ∀ {x z A n}, XP.Live f q x z → 0 < z → Tier d f 3 x A n →
      ∀ m, WaxYears d (fun _ => t) ((p.mint m).fleck _ j) z
        (fun i => (stamp m).visit e z (glyph d A i))) :
    Escort d t f j a q (opal.visit e) e ⟨opal, _, stamp⟩ p.mint where
  visit := rfl
  lights := h.lit p cut
  wax := wax
  cover := by

    intro x z A n live pos tier ε ep
    obtain ⟨L, hL⟩ := (h.earns tier live pos).dense p cut _ (wax live pos tier) ε ep
    refine ⟨L, ?_⟩
    filter_upwards [hL] with i hi
    change gap (opal z (glyph d A i)) (L.sup fun m => stamp m z (glyph d A i)) ≤ _
    rw [← e.gap_app, e.app_finset_sup]
    exact hi

/-- The asymptotic form doesn't depend on *which* local ribbon. -/
theorem Distant.changeRibbon {r r' : Ribbon o S} {e : W.Emb o.sys}
    {b : Banner B S W} {s : b.M → Sprig g}
    (esc : Escort d t f j a q r e b s)
    (h : Garnish d t f j a q r) (h' : Garnish d t f j a q r') :
    Distant d t f j a q r' e b s where
  reach := by
    intro _ _ _ _ live pos tier
    rw [esc.visit]
    exact (h.saturated tier live pos).unique (h'.saturated tier live pos)
  lights := esc.lights
  wax := esc.wax
  cover := esc.cover

end OAI.NumberTheory.Langlands.LatticeModifications.Inspector
