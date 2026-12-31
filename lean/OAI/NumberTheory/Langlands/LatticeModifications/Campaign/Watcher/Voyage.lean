module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher.Arrival
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Roll

/-!
# Bounds through a voyage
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
variable {C' : Scene Q l.field}

lemma holds_cross {x : C.Strings} {x' : C'.Strings} {n : ℕ} {d : ℝ} (hd : 0 < d)
    (h : Scene.CrossNear (.const d) x x') :
    Holds n x ↔ Holds n x' :=
  forall_congr' fun b => Tags.String.Synch.bounded_iff ⟨h.lat b, h.aux b⟩ hd

lemma holds_often (x : C.Strings) : ∀ᶠ n in atTop, Holds n x := by
  refine eventually_all.mpr fun b => ?_
  obtain ⟨m,hm⟩ := (x b).exists_bounded
  filter_upwards [eventually_ge_atTop m.toNat] with n hn
  exact hm.weaken (by omega)

lemma holds_rep (x : C.Strings) (n : ℕ) :
    Holds n x ↔ Holds n (C.rep C' x) :=
  let ⟨_,hd,h⟩ := C.exists_tagsNear C'
  holds_cross hd (h.rep_cross _)

lemma through_near (x y : C.Strings) (d : ℝ) :
    Through d x y ↔ C.Near (.const d) x y := .rfl

lemma holds_of_tier (w : Watcher v Q) (hv : w.view.Views Z) {i} {x : (v i).Pose Z}
    {n} (h : x.Tier n) : Holds n (w.strings hv i x) := by
  rw [Layout.holds_iff (w.sees i)]
  intro b
  rw [strings, Viewlet.Sees.atSlot_strings]
  exact (h _).bound _


lemma bounds_ready (w : Watcher v Q) (hv : w.view.Views Z) {i} {x : (v i).Pose Z}
    {n} (h : Holds n (w.strings hv i x)) {M : Layout l y Z} (ready : M.Ready (v i))
    (z s) : ((x.pair z).string s).Bounded n := by
  obtain ⟨b,rfl⟩ := hv.index.surjective z
  have k := (Layout.holds_iff (w.sees i)).mp h b
  rw [strings, Viewlet.Sees.atSlot_strings] at k
  exact ready.bounded (hv.index b) _ k _

variable (w : Watcher v Q) (hv : w.view.Views Z)
  (lim : Venue.Limit U Z v v0) (hc : w.view.Sees v0 C)

lemma launch_holds (x : C.Strings) (i) {n} (h : Holds n x) : Holds n (w.launch x i) :=
  (holds_rep ..).mp h

include hv lim hc

lemma launch_cross (d : ℝ) :
    ∀ᶠ i in U.f, ∀ x : C.Strings, Scene.CrossNear (.const d) x (w.launch x i) :=
  (w.close hv lim hc d).mono fun _ h _ => h.symm.rep_cross _

lemma launch_through (d : ℝ) :
    ∀ᶠ i in U.f, ∀ (x : C.Strings) y,
      Scene.CrossNear (.const d) x y ↔ Through d (w.launch x i) y :=
  (w.close hv lim hc d).mono fun _ h _ _ => h.symm.crossNear_iff

end Watcher
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
