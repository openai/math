module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Daywalk
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Shore
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Reading the kernel of a bare Illum deal

From any eye to a Pearl: a wire change along gears. The
width benchmark (Eye.w) stays fixed, as does the
plate mark; from an eye with constant literal year widths,
all year widths along this trajectory stay literally
constant too (by Daywalk's definition and Wave.marked:
approaches.le).
Thus an endpoint at this width to evaluate on, in our apparatus.
Here is what gets read exactly through this comparison.

* `Sounding` records such a trajectory; `sound` provides it.
* `ReadThrough` means two kernel subobjects correspond by two
  specified changes of wire, one at a time (`ReadsLeft`, `ReadsRight`),
  with a passive subobject in between.
  For the passive meaning (after physical battery extensions) see
  `../Reading` and `Openings`.
* `ReadThrough.at_pearls`: for bare Gallery pairing,
  such changes carry the kernels to the frames at those Pearls.
* `Pearl.sync` says what that frame is (reading the recipe;
  to continue to literal joint Pearl use Atrise).
* For paid subobjects one has also `Skates` (`Daywalk.skates`).
  Thus Wh can be read on the same line.
* For readings through two successive rounds,
  first peering (Noon) between eyes, then going to Pearl,
  one can simply apply `ReadThrough` in each round.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}

open Tide Stereo Filter

set_option autoImplicit false

/-- In the chamber used for pairing, each eye's selection
immediately gives this width check. -/
lemma chamber {t : Twin} {σ : Strait t} {u v}
    (h : t.Good) (x : σ.left.Wide u) (y : σ.right.Wide v) :
    σ.Wide (u+v) := by
  have g : t.fx.Graft t.fy t.face := ⟨by simp [h.left,h.right,h.ne], rfl⟩
  refine ⟨g.white_add x.1 y.1,lt_of_lt_of_le x.2 ?_,lt_of_lt_of_le y.2 ?_⟩
  · exact Rat.cast_le.mpr (le_add_of_nonneg_right (y.1.nonneg _))
  · exact Rat.cast_le.mpr (le_add_of_nonneg_left (x.1.nonneg _))

variable [Serre.Available.{0}] {F : Face}

lemma Daywalk.skates {a b : Slate f U m} {v B} {α : a.Change b}
    (h : Daywalk F v B a b α) :
    Slate.Skates F False v a b α := by
  refine Tide.Route.rec (motive := fun a b α _ => Slate.Skates F False v a b α) ?_ ?_ ?_ h
  · rintro a b α x y ⟨_,g,eq⟩
    exact Slate.Skates.edge g x.floats y.floats eq False.elim
  · exact fun _ ih => ih.symm
  · exact fun _ _ ih jh => ih.trans jh

def ReadThrough (e : Echo U f.W) {X X' Y Y' : f.A U}
    (a : IsoA (f.see U X) (f.see U X')) (b : IsoA (f.see U Y) (f.see U Y'))
    (k : Sb (X ⊗ₒ Y)) (l : Sb (X' ⊗ₒ Y')) :=
  ∃ m, ReadsLeft e.A a k m ∧ ReadsRight e.A b m l

section
variable {p : (f.years I).Buttons} {s : ℕ → ℕ} {t : Twin}
  {Z : Type} [GeneralizedBooleanAlgebra Z]
  {r : Recipe U (f.lamp m) Z} {wide fee}
  (re : Ready U p s t m)
  (hi : f.W.Inert)
  (good : r.Good (m.station U t.face) wide fee)

abbrev Pearl.cut (u : Pearl f U m t.fx) (v : Pearl f U m t.fy)
    (r : Recipe U (f.lamp m) Z) (z : Z) :=
  u.slate.frame v.slate r (u.fare + v.fare) z

include re hi good in
lemma Pearl.sync (e : Echo U f.W) (u : Pearl f U m t.fx) (v : Pearl f U m t.fy)
    (w : wide (u.fare + v.fare)) (z : Z) :
    (u.slate.fuse v.slate).IsIso ∧
    (f.see U).sub (u.cut v r z) =
      (u.slate.fuse v.slate).pull (r.k (u.fare + v.fare) _ z) := by
  have sp := Slate.splits re u.clicks.floats v.clicks.floats
  exact ⟨sp.fuse, Soak.crop (soaks e hi good) sp.poses w (joint_click re u.wave v.wave) z⟩

variable [Db.Law] {c d : Seal.Mode}

section
variable {a : (f.bare U F m c).Scope}

/-- From a bare eye to a Pearl, through width-preserving wave gears. -/
structure Sounding (x : StarFinder f U F m c) (i : a.Eye) where
  endpoint : Pearl f U m F
  path : IsoA (f.see U (x.lens.wire i)) (f.see U endpoint.slate.full)
  fare : endpoint.fare = i.w
  year : endpoint.year =ᶠ[U.f] (f.bare U F m c).year i.p
  walk : Daywalk F i.w ((f.bare U F m c).year i.p) (x.focus.rootSlate i) endpoint.slate path

theorem sound [TowKit] (h : Primed U p s F m)
    (x : StarFinder f U F m c) (i : a.Eye) :
    Nonempty (Sounding x i) := by
  obtain ⟨u, v, y, α, path⟩ := daywalk h (x.focus.wave h.staff i i.ok.live)
  exact ⟨u, α, v, y, path⟩
end

variable {a : (f.bare U t.fx m c).Scope} {b : (f.bare U t.fy m d).Scope}
  {x : StarFinder f U t.fx m c} {y : StarFinder f U t.fy m d}
  {i : a.Eye} {j : b.Eye}

include re hi good in
/-- Read a kernel of a bare pairing at the pearls. -/
theorem ReadThrough.at_pearls
    (u : Sounding x i) (v : Sounding y j)
    (ok : wide (i.w + j.w))
    (e : Echo U f.W) (z : Z) :
    ReadThrough e u.path v.path ((x.lens.shot i).kernel (y.lens.shot j) r z)
      (u.endpoint.cut v.endpoint r z) := by
  have origin :
      (x.lens.shot i).kernel (y.lens.shot j) r z =
        (x.focus.rootSlate i).frame (y.focus.rootSlate j) r (i.w+j.w) z := by
    change (aid _ ⊗ₐ aid _).pull _ = _
    rw [tMap_aid, Mor.aid_pull]
  rw [origin, Pearl.cut, u.fare, v.fare]
  have wet : Soak t.face r wide := soaks e hi good
  exact ⟨_,Daywalk.left good wet e re ok u.walk v.walk.ends.1 z,
    Daywalk.right good wet e re ok u.walk.ends.2 v.walk z⟩
end

/-! ## Passive meaning, also of unary cuts -/

variable {X X' Y Y' B C : f.A U}
  {e : Echo U f.W}
  (u : IsoA (f.see U (tUnit _)) (f.see U B))
  (v : IsoA (f.see U (tUnit _)) (f.see U C))

lemma ReadThrough.battery
    {α : IsoA (f.see U X) (f.see U X')} {β : IsoA (f.see U Y) (f.see U Y')}
    {p : Sb (X ⊗ₒ Y)} {q : Sb (X' ⊗ₒ Y')}
    (r : ReadThrough e α β p q)
    {g : IsoA (X ⊗ₒ B) (X' ⊗ₒ B)} {h : IsoA (Y ⊗ₒ C) (Y' ⊗ₒ C)}
    (γ : (f.see U).map g.hom = e.A.openR u α.hom)
    (δ : (f.see U).map h.hom = e.A.openR v β.hom) :
    ((flipReader g).hom ⊗ₐ h.hom).push (padR C (padL B p)) = padR C (padL B q) := by
  obtain ⟨_,l,r⟩ := r
  have sc := f.scales_see U
  exact read_open sc.exact sc.faithful_one u v l r γ δ

/-- A wire meeting a section cut (through its solo iso), passively. -/
def Slate.Takes (a : Slate f U m) (k : Sb (meal U (f.lamp m) a.box)) (p : Sb a.full) :=
  a.solo.hom.push ((f.see U).sub p) = k

lemma Slate.takes_clip (e : Echo U f.W) (hi : f.W.Inert)
    (a : Slate f U m) (k)
    (h : ∀ g : Tape (f.press m) a.box a.box, (mealMap U (f.lamp m) g).push k ≤ k) :
    a.Takes k (a.clip k) := by
  unfold Takes
  rw [clip_exact e hi a k h, a.solo.hom_epic.push_pull]

lemma Slate.Takes.battery {a b : Slate f U m} {k l p q}
    (x : a.Takes k p) (y : b.Takes l q)
    {α : a.Change b}
    (r : (a.mealIso b α).hom.push k = l)
    {g : IsoA (a.full ⊗ₒ B) (b.full ⊗ₒ B)}
    (γ : (f.see U).map g.hom = e.A.openR u α.hom) :
    g.hom.push ((tRight B).sub p) = (tRight B).sub q := by
  have s : α.hom.push ((f.see U).sub p) = (f.see U).sub q := by
    apply b.solo.hom_monic.push_injective
    rw [y, ← r, ← x, ← Mor.seq_push, ← Mor.seq_push]
    simp [mealIso]
  have sc := f.scales_see U
  apply sc.faithful_one.sub_injective
  rw [sc.exact.sub_push, γ, pushed_battery (F := f.see U) e.A u sc.exact,
    pushed_battery (F := f.see U) e.A u sc.exact,
    ← s, ← Mor.seq_push, ← Mor.seq_push]
  simp [Active.openR]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
