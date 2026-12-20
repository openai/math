module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower
namespace WC

variable {V : Type} {wt : V → ℝ}


namespace Contour

variable {H : V → Stage} {motion : ∀ v, (H v).Motion} {C : Stage}
variable (F G : Contour C motion)

def barMap {v} {g : F.loc v ⟶ₜ G.loc v}
    (h : g.Sends (F.base v) (G.base v)) (d) : F.bar v d ⟶ₒ G.bar v d :=
  g.win h (h.down d)

/-- Two-cut rebate defect; as in Spec.defect. -/
def defect (f : F.obj ⟶ₒ G.obj) {v} {g : F.loc v ⟶ₜ G.loc v}
    (h : g.Sends (F.base v) (G.base v)) (X : F.obj.Cut) (Y : G.obj.Cut)
    (d : ℝ) : ℝ :=
  len (G.trace v d (f.map X ⊔ Y)) -
    len ((F.barMap G h d).map (F.trace v d X) ⊔ G.trace v d Y)

end Contour

/-- A generating kit on fixed stages. -/
structure Kit (wt : V → ℝ) where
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
  prod {F G} : Label F → Label G →
    Ink Label (F.obj ×ₒ G.obj) (fun v => F.loc v ×ₜ G.loc v)
      (fun v => (F.base v).prod (G.base v))
  Arrow {F G} : Label F → Label G → (F.obj ⟶ₒ G.obj) →
    (∀ v, F.loc v ⟶ₜ G.loc v) → Prop

namespace Kit

attribute [instance] cFull cBounded hFull hBounded

variable (K : Kit wt)
abbrev Face := Contour K.C K.motion

/-- Kit hypotheses for generation. -/
class Law : Prop where
  has : ∃ F, Nonempty (K.Label F)
  rank_red {F} (a : K.Label F) (v) (X) : (F.red v X).rank = len X
  red_top {F} (a : K.Label F) (v) : F.red v ⊤ = ⊤
  red_bot {F} (a : K.Label F) (v) : F.red v ⊥ = ⊥
  d_bot {F} (a : K.Label F) : K.d a ⊥ = 0
  good_top {F} (a : K.Label F) : K.d a ⊤ ≠ ⊥
  bdd {F} (a : K.Label F) : ∃ r : ℝ, ∀ X, K.d a X ≤ ↑r
  usc {F} (a : K.Label F) (r : ℝ) : IsClosed {X | ↑r ≤ K.d a X}
  id {F} (a : K.Label F) : K.Arrow a a F.obj.id (fun v => (F.loc v).id)
  zero {F G} (a : K.Label F) (b : K.Label G) : K.Arrow a b 0 0
  comp {F G H} {a : K.Label F} {b : K.Label G} {c : K.Label H} {f f' g g'} :
    K.Arrow b c f g → K.Arrow a b f' g' →
    K.Arrow a c (f.comp f') (fun v => (g v).comp (g' v))
  add {F G} {a : K.Label F} {b : K.Label G} {f f' g g'} :
    K.Arrow a b f g → K.Arrow a b f' g' →
    K.Arrow a b (f + f') (g + g')
  neg {F G} {a : K.Label F} {b : K.Label G} {f g} :
    K.Arrow a b f g → K.Arrow a b (-f) (-g)
  fst {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow (K.prod a b).label a (F.obj.fst G.obj)
      (fun v => (F.loc v).fst (G.loc v))
  snd {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow (K.prod a b).label b (F.obj.snd G.obj)
      (fun v => (F.loc v).snd (G.loc v))
  inl {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow a (K.prod a b).label (F.obj.inl G.obj)
      (fun v => (F.loc v).inl (G.loc v))
  inr {F G} (a : K.Label F) (b : K.Label G) :
    K.Arrow b (K.prod a b).label (F.obj.inr G.obj)
      (fun v => (F.loc v).inr (G.loc v))
  sends {F G} {a : K.Label F} {b : K.Label G} {f g}
    (h : K.Arrow a b f g) (v) : (g v).Sends (F.base v) (G.base v)
  carries {F G} {a : K.Label F} {b : K.Label G} {f g}
    (h : K.Arrow a b f g) (v) {X Y} (hl : f.map X ≤ Y) :
      (g v).Carries (F.red v X) (G.red v Y)
  rebate {F G} {a : K.Label F} {b : K.Label G} {f g}
    (h : K.Arrow a b f g) (X Y) (s : Finset V) (d : V → ℝ) :
      K.d a X + K.d b Y +
        ↑(∑ v ∈ s, wt v * F.defect G f (sends h v) X Y (d v)) ≤
      K.d a (X ⊓ f.comap Y) + K.d b (f.map X ⊔ Y)

namespace Arrow
export Law (comp add neg sends carries rebate)
end Arrow

end Kit

end WC

end OAI.NumberTheory.ShaFiniteness
