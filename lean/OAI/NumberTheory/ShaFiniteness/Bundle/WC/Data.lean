module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Face

/-!
# Data for a real weak curve

Native labels live at faces. Bundle operations include changing any
finitely many base lattices (without changing the full reductions),
compatibly with all products, subobjects, quotients.

See `Basic`, `Spec` for the laws (`WC.Sound`).
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower

variable {V : Type}

namespace WC
variable {C : Stage} {H : V → Stage} {motion : ∀ v, (H v).Motion}

/-- A label-producing operation with prescribed output shapes,
returning also the reductions. -/
structure Ink (Label : Contour C motion → Type 2) (obj : C.Obj)
    (loc : ∀ v, Tower (motion v)) (base : ∀ v, (loc v).Lat) where
  red (v) : obj.Cut → (loc v).Sub
  mono (v) : Monotone (red v)
  label : Label ⟨⟨obj,loc,red,mono⟩,base⟩

end WC

open WC in
structure WC (wt : V → ℝ) where
  pos (v) : 0 < wt v
  C : Stage
  H : V → Stage
  motion : ∀ v, (H v).Motion
  unit (v) : (motion v).unit = 1
  cFull : C.Full
  cBounded : C.Bounded
  hFull (v) : (H v).Full
  hBounded (v) : (H v).Bounded
  Label : Contour C motion → Type 2
  d {F} : Label F → F.obj.Cut → WithBot ℝ

  prodLabel {F G} : Label F → Label G →
    Ink Label (F.obj ×ₒ G.obj) (fun v => F.loc v ×ₜ G.loc v)
      (fun v => (F.base v).prod (G.base v))
  piLabel {ι : Type} [Finite ι] {F : ι → Contour C motion} : (∀ i, Label (F i)) →
    Ink Label (C.pi fun i => (F i).obj) (fun v => Tower.pi fun i => (F i).loc v)
      (fun v => Tower.Lat.pi fun i => (F i).base v)
  subLabel {F} (a : Label F) (U) : d a U ≠ ⊥ → Label (F.sub U)
  quotLabel {F} (a : Label F) (U) : d a U ≠ ⊥ → Label (F.quot U)

namespace WC

attribute [instance] cFull cBounded hFull hBounded

variable {wt : V → ℝ} (W : WC wt)

abbrev Face := Contour W.C W.motion

structure Coat (F : W.Face) where
  origin : F.Bases
  near : ∀ᶠ v in cofinite, F.base v = origin v
  label : W.Label (F.reset origin)

structure Bundle extends face : Contour W.C W.motion where
  coat : W.Coat face

variable {W}

@[implicit_reducible]
def Coat.bundle {F} (c : W.Coat F) : W.Bundle := ⟨F,c⟩

def subWithLabel {F} (a : W.Label F) (U)
    (R : ∀ v, (F.loc v).Sub) (h : ∀ v, R v = F.red v U)
    (hg : W.d a U ≠ ⊥) : W.Label (F.subWith U R h) := by
  obtain rfl := funext h
  exact W.subLabel a U hg

namespace Bundle


variable (A B : W.Bundle)

/-- Bundle degree. -/
def deg (U : A.obj.Cut) : WithBot ℝ :=
  W.d A.coat.label U +
    ↑(∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v))

/-- Subbundle estimate requires a finite degree. -/
def Good (U : A.obj.Cut) : Prop := A.deg U ≠ ⊥

/-- Real price (junk if not good). -/
def price (U : A.obj.Cut) : ℝ := (A.deg U).unbotD 0

def mass : ℝ := A.price ⊤

/-- Degree zero on a cut. -/
def Neutral (U : A.obj.Cut) : Prop := A.deg U = 0

structure Semistable : Prop where
  top : A.Neutral ⊤
  le (U) : A.deg U ≤ 0

theorem good_iff (U) : A.Good U ↔ W.d A.coat.label U ≠ ⊥ := by
  simp [Good, deg]

theorem Good.price {A : W.Bundle} {U} (h : A.Good U) : A.deg U = ↑(A.price U) := by
  unfold Good at h
  unfold Bundle.price
  generalize A.deg U = x at *
  lift x to ℝ using h
  rfl

theorem price_eq {U} {r : ℝ} (h : A.deg U = ↑r) : A.price U = r := by
  rw [price,h]
  rfl


@[implicit_reducible]
def modify (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v) : W.Bundle :=
  ⟨A.face.reset L, A.coat.origin, (h.and A.coat.near).mono (fun _ k => k.1.trans k.2), A.coat.label⟩

@[implicit_reducible]
def prod : W.Bundle :=
  let z := W.prodLabel A.coat.label B.coat.label
  ⟨⟨⟨_,_,z.red,z.mono⟩,fun v => (A.base v).prod (B.base v)⟩,
   _, by
     filter_upwards [A.coat.near, B.coat.near] using fun _ h k => congrArg₂ Tower.Lat.prod h k,
   z.label⟩

@[implicit_reducible]
def pi {ι : Type} [Finite ι] (A : ι → W.Bundle) : W.Bundle :=
  let z := W.piLabel (fun i => (A i).coat.label)
  ⟨⟨⟨_,_,z.red,z.mono⟩,fun v => Tower.Lat.pi fun i => (A i).base v⟩,
   _, by
     filter_upwards [eventually_all.mpr fun i => (A i).coat.near]
     exact fun _ h => congrArg Tower.Lat.pi (funext h),
   z.label⟩

@[implicit_reducible]
def subWith (U : A.obj.Cut) (R : ∀ v, (A.loc v).Sub)
    (h : ∀ v, R v = A.red v U) (hg : A.Good U) : W.Bundle :=
  ⟨A.face.subWith U R h,
   _, A.coat.near.mono (fun v => congrArg (R v).subLat),
   subWithLabel A.coat.label U R h ((A.good_iff U).mp hg)⟩


@[implicit_reducible]
def sub (U : A.obj.Cut) (hg : A.Good U) : W.Bundle :=
  A.subWith U _ (fun _ => rfl) hg

@[implicit_reducible]
def quot (U : A.obj.Cut) (hg : A.Good U) : W.Bundle :=
  ⟨A.face.quot U, _, A.coat.near.mono (fun v => congrArg (A.red v U).quotLat),
   W.quotLabel A.coat.label U ((A.good_iff U).mp hg)⟩

@[simp] theorem good_modify {L h} {U : A.obj.Cut} :
    (A.modify L h).Good U ↔ A.Good U := by
  rw [good_iff,good_iff]; rfl

/-!
Note modification commutes *definitionally* with all these operations
(provided the new reference lattices are defined by the corresponding
operations on lattices). And `subWith`, `quot` and later `interval`
have faces definitionally given by `Contour` operations, independent of
the coats.
-/

/-- Pole at most k. -/
def Fee (f : A.obj ⟶ₒ B.obj) (k : ℝ) : Prop :=
  A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k

abbrev Integral (f : A.obj ⟶ₒ B.obj) : Prop := A.Fee B f 0

def Rational (f : A.obj ⟶ₒ B.obj) : Prop := ∃ k, A.Fee B f k

/-- Synchronization of the reduced graph with the full local map.
Independent, definitionally, of lattice modifications. -/
def Sync (f : A.obj ⟶ₒ B.obj) (v) (g : A.loc v ⟶ₜ B.loc v) : Prop :=
  ∀ x y, (x,y) ∈ (A.prod B).red v f.graph ↔ g x = y


structure Spec (f : A.obj ⟶ₒ B.obj) (v) (g : A.loc v ⟶ₜ B.loc v) : Prop where
  sync : A.Sync B f v g
  sends : g.Sends (A.base v) (B.base v)

/-- Shared hot action (when synchronized). -/
def hot (f : A.obj ⟶ₒ B.obj) (v) : A.loc v ⟶ₜ B.loc v := by
  classical
  exact if h : ∃ g, A.Sync B f v g then h.choose else 0

-- This context uses Sync as a proof (rather than hot); see specialization API.
variable {A B} {f : A.obj ⟶ₒ B.obj} {v : V} {g g' : A.loc v ⟶ₜ B.loc v}

theorem Sync.unique (h : A.Sync B f v g) (k : A.Sync B f v g') : g = g' :=
  Tower.Hom.ext fun _ => (h _ _).mp ((k _ _).mpr rfl)

theorem Sync.hot (h : A.Sync B f v g) : A.hot B f v = g := by
  have e : ∃ g, A.Sync B f v g := ⟨_,h⟩
  rw [Bundle.hot, dite_eq_left e]
  exact e.choose_spec.unique h

theorem Spec.unique (h : A.Spec B f v g) (k : A.Spec B f v g') : g = g' :=
  h.sync.unique k.sync

theorem Spec.hot (h : A.Spec B f v g) : A.hot B f v = g :=
  h.sync.hot


variable (A B)

theorem hot_modify {L h L' h'} :
    (A.modify L h).hot (B.modify L' h') f v = A.hot B f v := rfl

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
