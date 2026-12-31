module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault
import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Paint

/-!
# Wages and gross

Any number of slots; actual reserved worker sets (no persistence
required). Right chamber widths contribute the vertical dye;
this has no effect on gross.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} {g : Rise l B}
  {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {I : Type*} {U : UFrame I}

lemma Rise.Guard.bright_fresco (G : g.Guard y Z)
    {r : Station I l y} {a : Badges} {P : Reserve}
    (hv : G.view.Views a.slots) (h : r.Valid U a) (hP : r.Live U P a) :
    g.Bright (g.split (G.fresco r.s0 r.x P a)) := by
  refine g.bright_split _ fun i => ?_
  rw [G.eq]
  exact Sconce.live_bold h hP (hv.mem i)

namespace Crown

variable [Fintype B] [DecidableEq B] {D : Diadem g}
  (k : Crown D) (X : D.Rig) (hx : k.on X) (G : g.Guard y Z)

lemma price_weak {r : Station I l y} {a : Badges} (h : r.Valid U a) (P : Reserve) :
    k.price X hx (g.split (G.fresco r.s0 r.x P a)) ∈ X.farm.special.gd.weak := by
  refine (k.valid X hx).weak_of _ fun i d => ?_
  rw [Rise.sectionAt_split, Rise.Guard.fresco]
  rcases Sconce.slot_bold_or_zero h P (G.slot i) with hb|hz
  · exact (g.pane_bold i _ (by rw [G.eq]; exact hb)).1 d
  · simp [hz]

lemma price_cost (s : Schedule S.clock) x P (a : Badges) (hv : G.view.Views a.slots) :
    s.sigma a * (k.crop X).gross (k.price X hx (g.split (G.fresco s x P a))) =
      s.wage x P a := by
  rw [k.gross_split, Schedule.wage, ← Finset.prod_attach a.slots]
  congr 1
  apply Fintype.prod_equiv hv.index; intro; rfl

lemma ward_cost (r : Station I l y) (U : UFrame I) (a : Badges) P (hv : G.view.Views a.slots) :
    let w := k.ward X hx G r U a P hv
    w.σ * w.C.gross w.L = r.s0.wage r.x P a :=
  k.price_cost X hx G _ _ _ _ hv

end Crown
end OAI.NumberTheory.Langlands.LatticeModifications
