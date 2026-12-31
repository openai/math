module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting
public import OAI.NumberTheory.Langlands.LatticeModifications.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

open Wall

/-- Which slots are being viewed in a wall scene. -/
@[ext]
structure Viewlet (l : S.Scope p) (y : ℕ → S.QuakeShape) (I : Type) where
  slot : I → ℕ
  side : I → Bool
  neutral : ∀ i, Neutral l.perm ((y (slot i)).profile (side i)).word

namespace Viewlet
variable {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} (P : Viewlet l y I) {Z : Finset ℕ}

/-- Each slot viewed exactly once. -/
structure Views (Z : Finset ℕ) : Prop where
  mem (i : I) : P.slot i ∈ Z
  surj (k : Z) : ∃ i, P.slot i = k.1
  inj : Function.Injective P.slot

def Views.index {P : Viewlet l y I} (h : P.Views Z) : I ≃ Z :=
  Equiv.ofBijective (fun i => ⟨P.slot i, h.mem i⟩)
    ⟨fun _ _ e => h.inj (congrArg Subtype.val e), fun k =>
      (h.surj k).imp fun _ e => Subtype.ext e⟩

theorem Views.index_val {P : Viewlet l y I} (h : P.Views Z) (i : I) :
    (h.index i).val = P.slot i := rfl

variable [Fintype I] [DecidableEq I]

abbrev shape : Shape (l.roster I) where
  profile i := (y (P.slot i)).profile (P.side i)
  neutral := P.neutral

abbrev scene (v : Venue l y) : Scene P.shape l.field where
  tag j := v.tag (P.slot j.1)
    (((y (P.slot j.1)).arr (P.side j.1)).panelEquiv j.2)

/-- Scene strings and labels seen from a pose, even for partial views. -/
def strings (h : ∀ i, P.slot i ∈ Z) {v : Venue l y} (a : v.Pose Z) :
    (P.scene v).Strings := fun i => (a.pair ⟨_, h i⟩).string (P.side i)

def label (h : ∀ i, P.slot i ∈ Z) {v : Venue l y} (a : v.Pose Z) :
    (l.setting I).D := fun i => a.label ⟨_, h i⟩

namespace Views
variable {P} (h : P.Views Z) {v : Venue l y}

abbrev strings := P.strings h.mem (v := v)
abbrev label := P.label h.mem (v := v)

end Views

/-- `P.scene v` is `C`, including equality of shapes.
Use this as a hypothesis `h : P.Sees v C` when geometries are built
independently of the realization as slots. Eliminate via `cases h`,
reducing all transports to the definitional case. -/
inductive Sees (P : Viewlet l y I) (v : Venue l y) :
    {Q : Shape (l.roster I)} → Scene Q l.field → Prop
  | refl : Sees P v (P.scene v)

namespace Sees
variable {P} {v : Venue l y} {Q : Shape (l.roster I)} {C : Scene Q l.field}
variable (h : P.Sees v C)

/-- Extract viewed strings from a pose. -/
def strings (hv : ∀ i, P.slot i ∈ Z) (a : v.Pose Z) : C.Strings := by
  cases h
  exact P.strings hv a

/-- Extract a slot's string from viewed strings. -/
def atSlot (i : I) (x : C.Strings) : (v.quake (P.slot i)).String (P.side i) := by
  cases h
  exact x i

theorem atSlot_strings (hv : ∀ i, P.slot i ∈ Z) (i : I) (a : v.Pose Z) :
    h.atSlot i (h.strings hv a) = (a.pair ⟨_, hv i⟩).string (P.side i) := by
  cases h
  rfl

theorem ext_strings {x y : C.Strings} (he : ∀ i, h.atSlot i x = h.atSlot i y) : x = y := by
  cases h
  exact funext he

include h

theorem shape : Q = P.shape := by cases h; rfl

theorem eq {C' : Scene Q l.field} (h' : P.Sees v C') : C = C' := by
  cases h
  cases h'
  rfl

omit h

theorem eq_iff {C : Scene P.shape l.field} :
    P.Sees v C ↔ C = P.scene v := ⟨fun h => h.eq .refl, by rintro rfl; constructor⟩

theorem exists_of_shape (he : Q = P.shape) : ∃ C : Scene Q l.field, P.Sees v C := by
  cases he
  exact ⟨_, .refl⟩

theorem family_eq {T : Type*} {v : T → Venue l y} {C : T → Scene P.shape l.field}
    (hc : ∀ t, P.Sees (v t) (C t)) : C = fun t => P.scene (v t) :=
  funext fun t => eq_iff.mp (hc t)

end Sees

namespace Sees
variable {P} {v : Venue l y} {Q : Shape (l.roster I)} {C : Scene Q l.field}
    (h : P.Sees v C) (hv : P.Views Z)
    (hc : ∀ k : Z, (v.quake k).Complete)
    (x : C.Strings) (z : (l.setting I).D) (os : Badge → Offset S.n F)

include hc in
theorem pose_ext {a b : v.Pose Z} (s : h.strings hv.mem a = h.strings hv.mem b)
    (lab : hv.label a = hv.label b) (o : a.offset = b.offset) : a = b := by
  apply Venue.Pose.ext _ o
  funext k
  obtain ⟨i,rfl⟩ := hv.index.surjective k
  apply (hc _ (P.side i)).injective
  apply FieldSetup.Scope.Quake.Site.ext
  · have eq := congrArg (h.atSlot i) s
    rw [h.atSlot_strings, h.atSlot_strings] at eq
    exact eq
  · exact congrFun lab i

/-- Realize arbitrary strings and labels. -/
def pose : v.Pose Z where
  pair := Equiv.piCongrLeft (fun k : Z => (v.quake k).Pair) hv.index fun i =>
    ((hc (hv.index i)).proj (P.side i)).symm ⟨h.atSlot i x, z i⟩
  offset := os

theorem pose_site (i : I) :
    ((h.pose hv hc x z os).pair (hv.index i)).site (P.side i) = ⟨h.atSlot i x, z i⟩ := by
  rw [pose]
  dsimp only
  rw [Equiv.piCongrLeft_apply_apply]
  exact ((hc _).proj (P.side i)).apply_symm_apply _

@[simp]
theorem strings_pose : h.strings hv.mem (h.pose hv hc x z os) = x := by
  apply h.ext_strings
  intro i
  rw [h.atSlot_strings]
  exact congrArg FieldSetup.Scope.Quake.Site.string (h.pose_site hv hc x z os i)

@[simp]
theorem label_pose : P.label hv.mem (h.pose hv hc x z os) = z :=
  funext fun i => congrArg FieldSetup.Scope.Quake.Site.label (h.pose_site hv hc x z os i)

@[simp]
theorem pose_offset : (h.pose hv hc x z os).offset = os := rfl

theorem pose_strings (a : v.Pose Z) :
    h.pose hv hc (h.strings hv.mem a) (hv.label a) a.offset = a :=
  h.pose_ext hv hc (h.strings_pose ..) (h.label_pose ..) rfl

def poseEquiv : v.Pose Z ≃ C.Strings × (l.setting I).D × (Badge → Offset S.n F) where
  toFun a := (h.strings hv.mem a, hv.label a, a.offset)
  invFun s := h.pose hv hc s.1 s.2.1 s.2.2
  left_inv a := h.pose_strings hv hc a
  right_inv _ := Prod.ext (h.strings_pose ..) (Prod.ext (h.label_pose ..) rfl)

end Sees
