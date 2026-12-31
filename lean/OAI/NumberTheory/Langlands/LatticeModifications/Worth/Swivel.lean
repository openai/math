module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Watcher
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace

/-!
# Simultaneous watcher for the joint campaign

The pivot is stationary at the limiting spire, not necessarily along
the sequence. All quakes in the watched slots are ordinary.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

open Wall FieldSetup FieldSetup.Scope Campaign

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {s : Spire l}

structure Swivel (r : Station I l y) (A : Badges) (a : Airspace s) : Prop where
  valid : a.Valid
  stays : s.Stays r.v0
  slots : A.slots = s.slots

namespace Swivel

variable {r : Station I l y} {A : Badges} {a : Airspace s} (h : Swivel r A a)

abbrev B := Bool × Unit

def pick (s : Spire l) (b : Bool) : ℕ := if b then s.y else s.x

include h

lemma at_limit (b) : r.v0.quake (pick s b) = s.q := by
  cases b
  · exact h.stays.x
  · exact h.stays.y

lemma eq_shape (b) : y (pick s b) = s.q.shape :=
  congrArg Quake.shape (h.at_limit b)

lemma ordinary (k) (hk : k ∈ A.slots) : (y k).Ordinary := by
  have aux (b) : (y (pick s b)).Ordinary := by
    rw [h.eq_shape]
    exact h.valid.sane.ordinary
  rw [h.slots, Spire.slots, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact aux false
  · exact aux true

def view : Viewlet l y B where
  slot i := pick s i.1
  side _ := false
  neutral i := by
    rw [h.eq_shape]
    exact a.balanced

lemma pick_mem (b) : pick s b ∈ A.slots := by
  rw [h.slots]
  cases b
  · exact s.x_mem
  · exact s.y_mem

lemma views : h.view.Views A.slots where
  mem i := h.pick_mem i.1
  surj := by
    rintro ⟨k,hk⟩
    change ∃ i : B, pick s i.1 = k
    rw [h.slots, Spire.slots, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact ⟨(false,()),rfl⟩
    · exact ⟨(true,()),rfl⟩
  inj := by
    rintro ⟨_|_,⟨⟩⟩ ⟨_|_,⟨⟩⟩ he
    · rfl
    · exact (h.valid.sane.diff he).elim
    · exact (h.valid.sane.diff he.symm).elim
    · rfl

def quake (_ : Swivel r A a) (v : Venue l y) (b : Bool) : l.Quake :=
  ⟨s.q.shape, v.tag (pick s b)⟩

lemma tagged (v : Venue l y) (b) : v.quake (pick s b) = h.quake v b :=
  congrArg (fun x => Quake.mk x _) (h.eq_shape b)

lemma shows (v : Venue l y) :
    h.view.Shows v (fun i => h.quake v i.1) := fun i => h.tagged v i.1

abbrev scene (v : Venue l y) : Scene a.shape.duo l.field :=
  Quake.rowScene (I := B) (fun i => h.quake v i.1) (fun _ => false) (fun _ => a.balanced)

lemma sees (v : Venue l y) :
    h.view.Sees (Q := a.shape.duo) v (h.scene v) := (h.shows v).sees

def watch : Watcher (B := B) r.v a.shape.duo where
  view := h.view
  scene i := h.scene (r.v i)
  sees i := h.sees (r.v i)

variable {v : Venue l y}

lemma shows_spire (hv : s.Stays v) : h.view.Shows v (fun _ => s.q) := by
  rintro ⟨_|_, _⟩
  · exact hv.x
  · exact hv.y

lemma sees_spire (hv : s.Stays v) : h.view.Sees v a.scene.duo :=
  (h.shows_spire hv).sees

lemma seen : h.watch.view.Sees r.v0 a.scene.duo := h.sees_spire h.stays

/-- Literal raw pair in the stationary case. -/
def pair (hv : s.Stays v) (x : v.Pose A.slots) : s.Pair :=
  hv.pair (x.restrict (le_of_eq h.slots.symm))

lemma pair_left_label (hv : s.Stays v) (x : v.Pose A.slots) :
    (h.pair hv x).1.label = h.view.label h.views.mem x (false,()) :=
  hv.left_label (x.restrict (le_of_eq h.slots.symm))

lemma pair_right_label (hv : s.Stays v) (x : v.Pose A.slots) :
    (h.pair hv x).2.label = h.view.label h.views.mem x (true,()) :=
  hv.right_label (x.restrict (le_of_eq h.slots.symm))

lemma strings_spire (hv : s.Stays v) (x : v.Pose A.slots) :
    (h.sees_spire hv).strings h.views.mem x = a.pair (h.pair hv x) := by
  apply funext
  rintro ⟨_|_, ⟨⟩⟩
  · exact (h.shows_spire hv).strings h.views.mem x (false,())
  · exact (h.shows_spire hv).strings h.views.mem x (true,())

def back (i) (x : r.poses A i) : a.scene.duo.Strings :=
  h.watch.back h.views a.scene.duo i x

private lemma pair_aux (hv : s.Stays v) (x : v.Pose A.slots)
    {C} (hc : h.view.Sees (Q := a.shape.duo) v C) (d) :
    a.scene.duo.Near (.const d) (a.pair (h.pair hv x))
      (C.rep a.scene.duo (hc.strings h.views.mem x)) := by
  obtain rfl : C = a.scene.duo := hc.eq (h.sees_spire hv)
  rw [← h.strings_spire]
  exact ((Scene.TagsNear.refl _ _).rep_cross _).near

/-- In the stationary case, the watcher always sees the literal
raw pair (up to proximity at any depth). -/
lemma near_back {i} (hv : s.Stays (r.v i)) (x : r.poses A i) (d) :
    a.scene.duo.Near (.const d) (a.pair (h.pair hv x)) (h.back i x) :=
  h.pair_aux hv x (h.watch.sees i) d

omit h in
private lemma anchor {q : l.Quake} (ho : q.shape.Ordinary) (x : q.Pair)
    {b d n} (hx : (x.string b).Anchored d n) : x.Anchored d n := by
  intro c
  have u := Quake.ordinary_pair ho x c b
  constructor
  · intro i
    let j := Fin.cast (congrArg Nat.succ (Quake.word_length_eq q q c b)) i
    rw [u.lat i j rfl]
    exact hx.1 j
  · intro i
    rw [u.aux]
    exact hx.2 i

lemma moored {i n} {x : r.poses A i} :
    Sounding.ord.Tested (h.watch.side h.views) n x ↔ x.Moored n :=
  ⟨fun t z => anchor (h.ordinary z z.2) _ (t z),fun t z => t z _⟩

end Swivel
end OAI.NumberTheory.Langlands.LatticeModifications.Worth
