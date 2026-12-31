module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Net

/-!
# Anchors give finite arrival nets in the limit scene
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
variable {C' : Scene Q l.field} {u : Venue l y}

lemma atSlot_synch {p : Viewlet l y B} (hu : p.Sees u C) (hu' : p.Sees v0 C')
    {x : C.Strings} {x' : C'.Strings} {d : ℝ}
    (h : Scene.CrossNear (.const d) x x') (b : B) :
    Tags.String.Synch d (hu.atSlot b x) (hu'.atSlot b x') := by
  cases hu; cases hu'
  exact ⟨h.lat b, h.aux b⟩

def Kept (d : ℝ) (t : ℕ) (x : C.Strings) : Prop :=
  ∀ b, (x b).Anchored d t

lemma kept_cross {x : C.Strings} {x' : C'.Strings} {d : ℝ} {t : ℕ}
    (h : Scene.CrossNear (.const d) x x') :
    Kept d t x ↔ Kept d t x' :=
  forall_congr' fun b => Tags.String.Synch.anchor_iff ⟨h.lat b, h.aux b⟩

lemma kept_often (d : ℝ) (x : C.Strings) : ∀ᶠ t in atTop, Kept d t x := by
  have := l.field.sep
  exact eventually_all.mpr fun _ => Tags.String.often_anchor _ _

lemma kept_slot {p : Viewlet l y B} (h : p.Sees u C) (d : ℝ) (t : ℕ) (x : C.Strings) :
    Kept d t x ↔ ∀ b, (h.atSlot b x).Anchored d t := by
  cases h; rfl


lemma kept_net (C : Scene Q l.field) (d : ℝ) (t : ℕ) :
    ∃ s : Finset C.Strings, ∀ x : C.Strings, Kept d t x →
      ∃ y ∈ s, Scene.CrossNear (.const d) x y := by
  choose s _ hs using fun b => Tags.String.anchor_net (D := C.tags b) id d t
  let pack (y : ∀ b, ↥(s b)) : C.Strings := fun b => y b
  have finite := Set.finite_range pack
  refine ⟨finite.toFinset, fun x hx => ?_⟩
  choose y hy near using fun b => hs b (x b) (hx b)
  exact ⟨y, finite.mem_toFinset.mpr ⟨fun b => ⟨_, hy b⟩,rfl⟩,
    fun b => (near b).lat, fun b => (near b).aux⟩

variable (w : Watcher v Q) (hv : w.view.Views Z) (lim : Venue.Limit U Z v v0)
  (hc : w.view.Sees v0 C)

lemma kept_strings (i) (x : (v i).Pose Z) (d t) :
    Kept d t (w.strings hv i x) ↔
      ∀ z : Z, ((x.pair z).string (w.side hv z)).Anchored d t := by
  rw [kept_slot (w.sees i), ← hv.index.forall_congr_right]
  apply forall_congr'
  intro b
  rw [strings, Viewlet.Sees.atSlot_strings, ← w.side_slot hv b]
  rfl

lemma kept_tested (i) (x : (v i).Pose Z) (t : ℕ) :
    Kept ((t:ℝ)+1)⁻¹ t (w.strings hv i x) ↔ Sounding.ord.Tested (w.side hv) t x :=
  w.kept_strings ..


lemma close_of_slot {p : Viewlet l y B} (hv : p.Views Z)
    (hu : p.Sees u C) (hu' : p.Sees v0 C') (d : ℝ)
    (h : ∀ z : Z, TagSynch d (u.quake z).tag (v0.quake z).tag) :
    C.TagsNear C' d := by
  cases hu; cases hu'
  exact fun i => h (hv.index i.1) _

include hv lim hc

lemma close (d : ℝ) :
    ∀ᶠ i in U.f, (w.scene i).TagsNear C d := by
  have : ∀ᶠ i in U.f, ∀ z : Z, TagSynch d ((v i).quake z).tag (v0.quake z).tag :=
    eventually_all.mpr fun z => eventually_all.mpr fun _ => lim z z.property _ _
  exact this.mono fun i => close_of_slot hv (w.sees i) hc d

lemma back_cross (d : ℝ) :
    ∀ᶠ i in U.f, ∀ x, Scene.CrossNear (.const d)
      (w.strings hv i x) (w.back hv C i x) :=
  (w.close hv lim hc d).mono fun _ h _ => h.rep_cross _

lemma arrive (n : ℕ) :
    ∃ s : Finset C.Strings, ∀ᶠ i in U.f, ∀ x : (v i).Pose Z,
      Sounding.ord.Tested (w.side hv) n x →
      ∃ y ∈ s, Scene.CrossNear (.const ((n:ℝ)+1)⁻¹) (w.strings hv i x) y := by
  obtain ⟨s,hs⟩ := kept_net C ((n:ℝ)+1)⁻¹ n
  refine ⟨s,(w.back_cross hv lim hc ((n:ℝ)+1)⁻¹).mono fun i h x hx => ?_⟩
  obtain ⟨y,hy,c⟩ := hs _ ((kept_cross (h x)).mp ((w.kept_tested ..).mpr hx))
  exact ⟨_,hy,(h x).trans c⟩


omit lim hc in
lemma cast_off {d : ℝ} (hd : 0 < d) (y : C.Strings) :
    ∀ᶠ n in atTop, ∀ i x,
      Scene.CrossNear (.const d) (w.strings hv i x) y →
      Sounding.ord.Tested (w.side hv) n x := by
  have lim : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)⁻¹ ≤ d := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hd)
  filter_upwards [lim, kept_often d y] with n hn h i x c
  exact (w.kept_tested ..).mp fun b => ((kept_cross c).mpr h b).mono hn le_rfl

end Watcher
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign

