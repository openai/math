module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Clippings.ShadeEcho
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Truss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-! # Literal retake calculation for viewers -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open _root_.CategoryTheory _root_.Filter

variable {I J D ι : Type} {M : Machine J}

def Viewer.retake (v : Viewer M) (p : I → J) :
    Viewer (M.retake p) where
  lamp i := v.lamp (p i)
  mask i := v.mask (p i)

abbrev Viewer.colors (v : Viewer M) : J → Heart :=
  fun j => (v.lamp j).H

variable [Serre.Available.{0}]

@[instance_reducible] def Playbill.asRead
    (B : Playbill M D ι) (v : Viewer M) (W : UFrame J) : Playbill M D ι :=
  { B with reader := v.reader W }

namespace Viewer

variable {S : I → Type}
  {p : ∀ i, S i → J} {U : UFrame I} {V : ∀ i, UFrame (S i)} {W : UFrame J}
  (v : Viewer M)
  (q : Heart.Truss U V W v.colors p)

open scoped Ac

abbrev glowOk (W : UFrame J) (x : Batch M.N) :=
  (Heart.plan W v.colors).ok (v.obj x)
abbrev seen (W : UFrame J) (x : Batch M.N) :=
  (Heart.plan W v.colors).totalObj (v.obj x)
abbrev sight (W : UFrame J) {x y : Batch M.N} (f : MX M x y) :
    Mor (v.seen W x) (v.seen W y) :=
  (Heart.plan W v.colors).totalMap _ _ (v.map f)

def brace (x : Batch M.N) (hx : v.glowOk W x) :
    Heart.Clasp (H := fun i => Heart.step (V i) (v.colors ∘ p i))
      q.E (v.seen W x)
      (fun i => (v.retake (p i)).seen (V i) (x.retake (p i))) :=
  q.clasp _ hx

theorem brace_rel {x y} (hx : v.glowOk W x) (hy : v.glowOk W y)
    (f : MX M x y) :
    (v.brace q _ hx).Rel (v.brace q _ hy)
      (v.sight W f)
      (fun i => (v.retake (p i)).sight (V i) (f.retake (p i))) :=
  q.rel _ _ hx hy (v.map f)

end Viewer

namespace Clippings
variable [AddCommGroup D] {S : I → Type}
  {p : ∀ i, S i → J} {U : UFrame I} {V : ∀ i, UFrame (S i)} {W : UFrame J}
  (c : Clippings U M p)
  (h : Heading D ι)
  (B : Playbill M D ι) (C : ∀ i, Playbill (M.retake (p i)) D ι)
  {T : Type} [SmallCategory T]
  (v : Viewer M) (a : Abacus M D T)

-- Avoid unfolding projection chains.
set_option backward.isDefEq.lazyProjDelta false

/-- Live cells are value-bounded for the viewer. -/
def ClearFilm (W : UFrame J) :=
  ∀ x t, (c.front B h a).live x t →
    (Heart.plan W v.colors).ok (v.obj (c.raw B h a x t).box)

variable (q : Heart.Truss U V W v.colors p)

/-- Cell identification with precisely the clasp for the given step splitting,
including cells over seeds whose widths can vary in the rows. -/
def coilsView (ok : c.ClearFilm h B v a W) :
    Heart.Coils (H := fun i => Heart.step (V i) (v.colors ∘ p i)) (J := Heart.step W v.colors)
      U q.E
      (c.front (B.asRead v W) h a)
      (fun i => c.shade i (a.retake (p i)) h ((v.retake (p i)).reader (V i))) where
  clasp u := v.brace q _ (ok _ _ u.live)
  rel := by
    intro u z e
    cases e with
    | @map x t r y s f =>
      exact v.brace_rel q (ok x t y) (ok x r s)
        (a.nav (c.frontBill h B) ((c.forget _).obj x) f)
    | @stroke x x' t y s e =>
      have k := v.brace_rel q (ok x t y) (ok x' t s)
        (a.stroke (c.frontBill h B) ((c.forget _).map e) t)
      cases e <;> exact k

/-- The explicit window in a viewer retake. -/
def panesView (k : c.Valid)
    (stable : ∀ x d, h.live x d → ∀ᶠ u in nhds 0,
      c.flat.st.F.supports u → 0 ≤ u → h.live (x+u) d)
    (ok : c.ClearFilm h B v a W) :
    c.Panes h (B.asRead v W)
      (fun i => (C i).asRead (v.retake (p i)) (V i)) q.E a
      (fun i => a.retake (p i)) :=
  c.panes _ _ _ _ _ _ k (k.lit _ h a stable _) (c.coilsView h B v a q ok)

end Clippings
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
