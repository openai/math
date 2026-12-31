module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Across
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Guard

/-!
# Bounce from a prelimit point to limiting positions

Like `Watcher.depart` in `Watcher/Departure` (proof adapted below),
but keeping exact equality in one bank for the back point.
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

lemma crossNear_of_synch {C' : Scene Q l.field} {u : Venue l y}
    {p : Viewlet l y B} (hu : p.Sees u C) (hu' : p.Sees v0 C')
    {x : C.Strings} {x' : C'.Strings} {d : ℝ}
    (h : ∀ b, Tags.String.Synch d (hu.atSlot b x) (hu'.atSlot b x')) :
    Scene.CrossNear (.const d) x x' := by
  cases hu; cases hu'
  exact ⟨fun b => (h b).1, fun b => (h b).2⟩

variable (w : Watcher v Q) (hv : w.view.Views Z)
  (lim : Venue.Limit U Z v v0) (leg : ∀ z ∈ Z, (v0.quake z).Legal)
  (hc : w.view.Sees v0 C)
include hv lim leg hc

lemma snap (d : ℝ) :
    ∀ᶠ i in U.f, ∀ x : (v i).Pose Z, ∃ y' : v0.Pose Z,
      hc.strings hv.mem y' = w.back hv C i x ∧
        ∀ z s, Tags.String.Synch d ((y'.pair z).string s) ((x.pair z).string s) := by
  choose c h using fun z : Z => Scope.Quake.Open.toll (leg z z.property).orders
  obtain ⟨D,hD⟩ := (Set.finite_range c).bddAbove
  let t := d + max 0 D
  have sync : ∀ᶠ i in U.f, ∀ z : Z, TagSynch t ((v i).quake z).tag (v0.quake z).tag :=
    eventually_all.mpr fun z => eventually_all.mpr fun _ => lim z z.property _ t

  filter_upwards [sync, w.back_cross hv lim hc t] with i hi hback x
  let y := w.back hv C i x
  have hx : Scene.CrossNear (.const t) (w.strings hv i x) y := hback x
  have lab : Nonempty (l.setting B).D := inferInstance
  let y' := hc.pose hv (fun z => (h z).complete) y lab.some 1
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
  exact ⟨y', hc.strings_pose hv .., both⟩

end Watcher

/-- Both orders match through the given depth, uniformly. -/
lemma image_limit (lim : Venue.Limit U Z v v0) (leg : ∀ z ∈ Z, (v0.quake z).Legal)
    (d : ℝ) :
    ∀ᶠ i in U.f, ∀ x : (v i).Pose Z, ∃ y' : v0.Pose Z, ∀ z s,
      Tags.String.Synch d ((y'.pair z).string s) ((x.pair z).string s) := by
  let g : Rise l Z := ⟨fun i => y i, fun i => (leg i.1 i.2).neutral⟩
  let G : g.Guard y Z := ⟨.refl _, fun _ => rfl⟩
  let w : Watcher v (g.shape g.base) :=
    { view := G.view
      scene i := g.scene g.base (G.tags (v i))
      sees i := G.sees (v i) }
  filter_upwards [w.snap G.views lim leg (G.sees v0) d] with i hi x
  obtain ⟨y',-,h⟩ := hi x
  exact ⟨y',h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
