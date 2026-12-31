module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Across
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Departing from fixed limit strings; anchoring both orientations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type*} {U : UFrame I} {v : I → Venue l y}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}

variable {Z : Finset ℕ} {v0 : Venue l y}


namespace Watcher
open FieldSetup

variable (w : Watcher v Q) (hv : w.view.Views Z)
  (lim : Venue.Limit U Z v v0) (leg : ∀ z ∈ Z, (v0.quake z).Legal)
  (hc : w.view.Sees v0 C)
include hv lim leg hc

lemma depart (d : ℝ) (hd : 0 < d) :
    ∃ D ≥ d, ∀ y : C.Strings, ∀ᶠ n : ℕ in atTop, ∀ᶠ i in U.f,
      ∀ x : (v i).Pose Z, Scene.CrossNear (.const D) (w.strings hv i x) y →
        x.Anchored d n ∧ ∀ z s, ((x.pair z).string s).Bounded n := by
  choose c h using fun z : Z => Scope.Quake.Open.toll (leg z z.property).orders
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  let t := d + max 0 D
  refine ⟨t, le_add_of_nonneg_right (le_max_left ..), fun y => ?_⟩
  have lab : Nonempty (l.setting B).D := inferInstance
  let y' := hc.pose hv (fun z => (h z).complete) y lab.some 1
  have anchored : ∀ᶠ n in atTop, y'.Anchored d n :=
    eventually_all.mpr fun z => (y'.pair z).often_anchor _
  have sync : ∀ᶠ i in U.f, ∀ z : Z, TagSynch t ((v i).quake z).tag (v0.quake z).tag :=
    eventually_all.mpr fun z => eventually_all.mpr fun _ => lim z z.property _ t

  filter_upwards [anchored, y'.eventually_tier] with n ha ht
  filter_upwards [sync] with i hi x hx
  have both (z : Z) (s) : Tags.String.Synch d
      ((y'.pair z).string s) ((x.pair z).string s) := by
    have le : d + c z ≤ t := add_le_add le_rfl
      ((hD (mem_range_self z)).trans (le_max_right ..))
    obtain ⟨b,rfl⟩ := hv.index.surjective z
    apply (h _).synch ((hi _).symm.mono le) _ _ (w.view.side b)
    apply Tags.String.Synch.mono _ le
    rw [← show hc.strings hv.mem y' = y from hc.strings_pose ..] at hx
    have k := atSlot_synch hc (w.sees i) hx.symm b
    rw [strings, Viewlet.Sees.atSlot_strings, Viewlet.Sees.atSlot_strings] at k
    exact k
  exact ⟨fun z s => (both z s).anchor_iff.mp (ha z s),
    fun z s => ((both z s).bounded_iff hd).mp ((ht z).bound s)⟩

end Watcher
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
