module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Plate

/-!
# Recognizing the physical fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Wall Campaign

namespace Census.Shines

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
  {c : Census}
  {I : Type*} {U : UFrame I}

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

lemma raw_eq (h : c.Shines) (hk : c.accept k) (X : D.Rig) (hx : k.on X)
    (G : g.Guard y Z) {Z'} (hv : G.view.Views Z') {v : I → Venue l y} {v0}
    (fit : D.Fits (G.tags v0)) (lim : Venue.Limit U Z' v v0) (d) :
    ∀ᶠ i in U.f, ∀ s : (v i).Pose Z',
      (k.lamp X (G.tags v0)).raw (G.watcher v) hv d i s =
        k.fee X hx d (k.loc _ (G.sites (G.views_iff.mp hv).le s)) := by
  obtain rfl := G.views_iff.mp hv
  obtain ⟨r,reg⟩ := (h.proper hk fit X).regular d
  filter_upwards [(G.watcher v).close hv lim (G.sees v0) r] with i hi s
  erw [k.fee_loc,Statute.raw,G.watcher_label]
  symm
  apply (k.cal fit X).plate d hi.symm
  · intro z hz
    exact reg.plateau _ le_rfl _ _ _ hz
  · erw [Rise.costume, Scene.costume_strings, ← G.watcher_strings]
    exact (hi.rep_cross _).symm

lemma fee (h : c.Shines) (hk : c.accept k) (X : D.Rig) (hx : k.on X)
    (G : g.Guard y Z) {a : Badges} (hv : G.view.Views a.slots)
    {r : Station I l y} (fit : D.Fits (G.tags r.v0)) (valid : r.Valid U a)
    (P : Reserve) (d) :
    (k.ward X hx G r U a P hv).fee d =
      voice fun s => k.fee X hx d (k.loc _ (G.sites (G.views_iff.mp hv).le s.2)) := by
  funext w
  apply congrArg lim
  apply Filter.map_congr
  filter_upwards [w.tendsto.eventually (h.raw_eq hk X hx G hv fit valid.v d)]
  exact fun _ hm => hm _

end Census.Shines
end OAI.NumberTheory.Langlands.LatticeModifications
