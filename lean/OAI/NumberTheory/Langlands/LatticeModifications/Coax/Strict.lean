module
public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared

/-!
# Reprinting pencils

Contract for agreement using two presentations of a bare station.
Consider a pencil fitting the native tester via certain constructions.
Even the strict tester (all through-window matrices) can accommodate
**this very pencil**: raw packets and matrices give a pencil there;
evaluation readings agree by natural isomorphism, even respecting
explicit frames at live seeds.

`Bound` tracks inventory policy if needed, and `Cabled` is the common
special case without such a restriction on the inventory in use.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coax
open Bonus Emission PIT Supply FullTest _root_.CategoryTheory DG Probe

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {σ τ : Type} {d : σ → ℕ} {g : τ → ℕ}

def coast {M : Machine I} (j : Line ℚ g ⥤ Line ℚ d)
    (r : Ruler M Idle (Line ℚ d)) : Ruler M Idle (Line ℚ g) where
  tag := r.tag ∘ j.obj
  reel := ⟨r.reel.packet ∘ j.obj,fun f => r.reel.map (j.map f)⟩

def Koszul {ι : Type} (S : Test ι) (p : Line ℚ d ⥤ S.Packet) :=
  ∀ (x i) {h : ℚ} (hh : 0 ≤ h), S.null (Cube.tot (Probe.koszul d x i hh ⋙ p))

def Keeps (j : Line ℚ g ⥤ Line ℚ d) :=
  ∀ (ι : Type) (S : Test ι) (p : Line ℚ d ⥤ S.Packet), Koszul S p → Koszul S (j ⋙ p)

variable (P : Port K T) (π : (I → Tokens) → Prop)

abbrev Rule (d : σ → ℕ) := Ruler P.M Idle (Line ℚ d)

inductive Bound (π : (I → Tokens) → Prop) (p : P.x.Buttons) (s : ℕ → ℕ) :
    {σ : Type} → {d : σ → ℕ} → Rule P d → Prop
| day {σ : Type} [Finite σ] {L : Daylot σ}
    (ok : L.Ok P.F s)
    (covers : (L.stencil P.F).Covers P.F.cone)
    (enters : (L.stencil P.F).route.Enters (Lab.orthant σ) P.F.cone)
    {z : P.x.Floatwheel p P.m L} (ready : z.Ready P.U P.F) (budget : π z.atlas.whole) :
    Bound π p s z.ruler
| cut {σ τ : Type} {d : σ → ℕ} {g : τ → ℕ} {r : Rule P d}
    (j : Line ℚ g ⥤ Line ℚ d) (add : j.Additive) (k : Keeps j)
    (h : Bound π p s r) :
    Bound π p s (coast j r)

variable (r : Rule P d)

def Allowed :=
  ∀ t, (stock P π).book.ok (r.sheet t)

def page (a : Allowed P π r) (t : Line ℚ d) : (stock P π).test.Packet :=
  ⟨_,a t⟩

def write (a : Allowed P π r) {t u} (f : t ⟶ u) :
    page P π r a t ⟶ page P π r a u :=
  (stock P π).book.arrow _ _ (r.reel.map f)

structure Acts : Prop where
  allowed : Allowed P π r
  go {t u} (f : t ⟶ u) : (stock P π).book.Go false (r.sheet t) (r.sheet u) (r.reel.map f)
  id t : write P π r allowed (𝟙 t) = 𝟙 _
  comp {t u v} (f : t ⟶ u) (g : u ⟶ v) :
    write P π r allowed (f ≫ g) = write P π r allowed f ≫ write P π r allowed g

def Acts.line {P : Port K T} {π} {r : Rule P d} (a : Acts P π r) :
    Line ℚ d ⥤ (stock P π).test.Packet where
  obj := page P π r a.allowed
  map := write P π r a.allowed
  map_id := a.id
  map_comp := a.comp

structure Print (r : Rule P d) : Prop where
  runs : r.Runs P.bill.edict
  acts : Acts P π r
  shared i {t u} (f : t ⟶ u) :
    (roll P π).live i (acts.line.obj t) → (roll P π).live i (acts.line.obj u) →
    (roll P π).map i (acts.line.map f) =
      P.roll.map i ((r.pipe P.bill.edict runs).map f)

/-- In particular, matches the films when the stencil is calibrated. -/
def Print.satin {P : Port K T} {π} {r : Rule P d} (h : Print P π r) :
    (P.roll.via (r.pipe P.bill.edict h.runs)).Match ((roll P π).via h.acts.line) where
  live := id
  iso _ _ _ := Iso.refl _
  test i _ _ f a b := (Category.comp_id _).trans
    ((h.shared i f a b).symm.trans (Category.id_comp _).symm)
  edge _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

structure Receipt (s : ℕ → ℕ) (r : Rule P d) : Prop extends Print P π r where
  add : acts.line.Additive
  koszul : Koszul _ acts.line
  agrees {Y : Mint P.heart} (y : Y.Good 1) {m e} (ce : e.Certified)
      {z : P.Sibling m e} (w : P.Monitor s Y π z)
      (x : P.bill.studio.Sightline P.F.cone m Y) :
    let l := r.pipe P.bill.edict runs
    let o := acts.line
    ∃ i : ∀ t, P.bill.studio.seen P.F.cone m Y (l.obj t) ≅ w.seen (o.obj t),
      (∀ {t u} (f : t ⟶ u) X,
        ((P.bill.studio.sight P.F.cone m Y).obj X).map (l.map f) ≫ (i u).hom.app X =
          (i t).hom.app X ≫
            ((w.view.h ⋙ (stock P π).test.observe Y.metal.C).obj X).map (o.map f)) ∧
      ∀ j t h, (i t).hom.app (P.earned m j) ≫ (w.iso j (o.obj t) h).hom =
        (x.iso (P.key j) (l.obj t) h).hom

abbrev Cabled (p : P.x.Buttons) (s : ℕ → ℕ) (r : Rule P d) :=
  Bound P FullTest.free p s r

abbrev official := stock P FullTest.free

abbrev Reprint (s : ℕ → ℕ) (r : Rule P d) :=
  Receipt P FullTest.free s r

structure Power (p : P.x.Buttons) (s : ℕ → ℕ) : Prop where
  strict {σ : Type} {d : σ → ℕ} {r : Rule P d} :
    Cabled P p s r → Reprint P s r
  trimmed {π : (I → Tokens) → Prop} {σ : Type} {d : σ → ℕ} {r : Rule P d} :
    (stock P π).Arsenal s → Bound P π p s r → Receipt P π s r
  high {π : (I → Tokens) → Prop} {σ : Type} [Fintype σ] {d : σ → ℕ}
      {v : Lab.Stencil σ P.F} (arm : (stock P π).Arsenal s) (q : (studio P π).test.Pencil d v)
      (e : v.route.Enters (Lab.orthant σ) P.F.cone) :
    (studio P π).High q

section

variable {P} {p : P.x.Buttons} {s : ℕ → ℕ}

omit [Serre.Available] in
theorem Cabled.day [Finite σ] {L : Daylot σ}
    (ok : L.Ok P.F s)
    (covers : (L.stencil P.F).Covers P.F.cone)
    (enters : (L.stencil P.F).route.Enters (Lab.orthant σ) P.F.cone)
    {z : P.x.Floatwheel p P.m L} (ready : z.Ready P.U P.F) :
    Cabled P p s z.ruler :=
  Bound.day ok covers enters ready trivial

omit [Serre.Available] in
theorem Cabled.cut {r : Rule P d}
    (j : Line ℚ g ⥤ Line ℚ d) (add : j.Additive) (k : Keeps j)
    (h : Cabled P p s r) : Cabled P p s (coast j r) :=
  Bound.cut j add k h

end

def Receipt.issue {P : Port K T} {π} [Finite σ] {r : Rule P d} {s} (h : Receipt P π s r)
    {v} (c : r.Calibrated P.bill.edict v) :
    (stock P π).test.Pencil d v where
  f := h.acts.line
  add := h.add
  rank := c.rank
  label := c.label
  koszul := h.koszul

abbrev Receipt.film {P : Port K T} {π} [Fintype σ] {r : Rule P d} {s}
    (h : Receipt P π s r) {v} (c : r.Calibrated P.bill.edict v) :
    ((small P).film c.pencil).Match ((studio P π).film (h.issue c)) :=
  h.toPrint.satin

variable {P π r}

theorem Receipt.cut {s} (h : Receipt P π s r)
    (j : Line ℚ g ⥤ Line ℚ d) (add' : j.Additive) (k : Keeps j) :
    Receipt P π s (coast j r) where
  runs := {
    accepts t := h.runs.accepts (j.obj t)
    go f := h.runs.go (j.map f)
    id t := (j ⋙ r.pipe _ h.runs).map_id t
    comp f g := (j ⋙ r.pipe _ h.runs).map_comp f g
  }
  acts := {
    allowed t := h.acts.allowed (j.obj t)
    go f := h.acts.go (j.map f)
    id t := (j ⋙ h.acts.line).map_id t
    comp f g := (j ⋙ h.acts.line).map_comp f g
  }
  shared i _ _ f := h.shared i (j.map f)
  add := by
    have := h.add
    exact inferInstanceAs (j ⋙ h.acts.line).Additive
  koszul := k _ _ _ h.koszul
  agrees y _ _ ce _ w x := by
    obtain ⟨i,n,p⟩ := h.agrees y ce w x
    exact ⟨fun t => i (j.obj t),fun f => n (j.map f),fun v t => p v (j.obj t)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Coax
