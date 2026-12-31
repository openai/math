module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GearLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Equinox

/-!
# Enhanced panning through motion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Gear

variable {A B : DGCat.{0}} [Stable A] [Stable B] {E : Ac.{0}}

/-- Draw a wire comparison δ using an enhanced identification of the two gears.
Read it at x (and through Y); it carries frame p into q over δ. -/
def Draw (f g : Gear A B) (Y : AF B.triCat.ac E)
    {x : A.triCat.ac} {a b : E} (p : IsoA (Y (f.ac x)) a) (q : IsoA (Y (g.ac x)) b)
    (δ : IsoA a b) : Prop :=
  ∃ i, f.Gel g i ∧
    Y.map ((aiso i).app x).hom ≫ₐ q.hom = p.hom ≫ₐ δ.hom

end Gear

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}

namespace StarFinder

variable {F : Face} {m : f.records I} {c : Seal.Mode}

variable {a : (f.bare U F m c).Scope} {g : StarFinder f U F m c} {i j : a.Eye}

abbrev Spray (g : StarFinder f U F m c) (i j : a.Eye) (δ : IsoA i.raw j.raw) :=
  Gear.Draw (g.focus.gaze i.p) (g.focus.gaze j.p) (f.money U).H0 (g.snap i) (g.snap j) δ

def Peers.Ice (p : g.Peers i j) : Prop :=
  ∃ t, (g.focus.gaze i.p).Gel (g.focus.gaze j.p) t ∧
    p.test = (aiso t).post (f.money U).H0

end StarFinder

namespace Crossing

variable (r : Crossing f U)

abbrev through := Gear.ofMap r.go

/-- Choice of pointing for go.h, taking annual songs to annual songs. -/
structure Handle where
  atRoot : IsoA (r.through.ac r.left.seed) r.right.seed
  sounds (s) : Matinee.Sends ⟨_, atRoot⟩ (r.left.song s) (r.right.song s)

variable {r} (p : r.Handle)

@[implicit_reducible]
def Handle.flick : Flick r.left r.right r.go where
  reel := ⟨_, p.atRoot⟩
  directs := ⟨Iso.refl r.go.h⟩
  sounds := p.sounds

/-- Enhanced viewer identification, with wire comparison δ at our pointing. -/
abbrev Handle.Wires (a : r.A) (b : r.B) {s : r.left.Scope} {t : r.right.Scope}
    (i : s.Eye) (j : t.Eye) (δ : (a.foot i).Change (b.foot j)) :=
  Gear.Draw (a.focus.gaze i.p) (r.through.seq (b.focus.gaze j.p)) (f.money U).H0
    (a.lens.read i).symm
    (((b.focus.Γ j.p).iso p.atRoot).trans (b.lens.read j).symm)
    δ

def Handle.Pans :=
  ∀ (a : r.A) (b : r.B) {s : r.left.Scope} {t : r.right.Scope}
    (i : s.Eye) (j : t.Eye) (w : Qty), i.w = w → j.w = w →
    ∃ δ, r.Traverse False w a b i j δ ∧ p.Wires a b i j δ

end Crossing

class PanLaw : Prop where
  spray {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    {F : Face} {m : f.records I} {c : Seal.Mode}
    (g : StarFinder f U F m c) {w i j δ} :
    Swing w i j δ → g.Spray i j δ
  entry {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
    (r : Crossing f U) : ∃ p : r.Handle, p.Pans

/-! ### In relation to Equinox, Motion -/

open Objective.Scope

lemma StarFinder.Peers.replace [PanLaw] {F : Face} {m : f.records I} {c : Seal.Mode}
    {g : StarFinder f U F m c} {a : (f.bare U F m c).Scope} {i j : a.Eye}
    (p : g.Peers i j) :
    ∃ q : g.Peers i j, q.δ = p.δ ∧ q.Ice := by
  obtain ⟨t, gel, sq⟩ := PanLaw.spray g p.swing
  exact ⟨{ p with test := (aiso t).post _, base := sq }, rfl, t, gel, rfl⟩

namespace Crossing.Handle

variable {r : Crossing f U} {p : r.Handle}

lemma glows {a : r.A} {b : r.B} {s : r.left.Scope} {t : r.right.Scope}
    {i : s.Eye} {j : t.Eye} {δ : (a.foot i).Change (b.foot j)} (h : p.Wires a b i j δ) :
    p.flick.Glow a.lens b.lens i j δ := by
  suffices Spots p.flick.reel (a.focus.Γ i.p) (b.focus.Γ j.p)
      (a.lens.read i).symm (b.lens.read j).symm δ from this
  obtain ⟨u, _, sq⟩ := h
  exact Spots.iff_wheel.mpr ⟨(aiso u).post (f.money U).H0, sq⟩

lemma steps (h : p.Pans) : r.Steps False p.flick := by
  intro a b s t i j w h₁ h₂
  obtain ⟨δ, t, g⟩ := h a b i j w h₁ h₂
  exact ⟨δ, t, glows g⟩

end Crossing.Handle

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
