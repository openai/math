module

public import OAI.NumberTheory.Langlands.LatticeModifications.Festive
public import OAI.NumberTheory.Langlands.DG.Audible.AudiblePost

/-!
# Detecting a slide after an invertible key

Consider the situation

```
small --key≅--> large --F--> large'
```

For compatibility with actors through F it suffices
to check rides at both large venues for the carriage on the
small seeds.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene
open Lab DG _root_.CategoryTheory

variable {ι : Type} {L : Lab ι} {m : Seal.Mode} {A : Scene L}
    {V W : L.Venue}
    {k : A.seed.Rep V.C.Obj} {u : (A.sec m).C ⟶ V.C} {r : ℝ}
    (h : A.At m V.P.price k r u)
include h

lemma At.cord_acoustic (a : A.Ready)
    (b : ∀ i j, ∃ z ∈ L.tube, ∃ p,
      (V.P.price z).High p (k.obj i) ∧ (V.P.price z).Low (p+1) (k.obj j)) :
    A.Acoustic m := by
  refine ⟨a,fun i j => ?_⟩
  obtain ⟨z,hz,p,x,y⟩ := b i j
  let g := h.gen.some.symm
  exact ⟨z,hz,p,(h.runs hz).high_iff.mp ((V.P.price z).high_iso x (Graph.Rep.isoAt g i)),
    (h.runs hz).low_iff.mp ((V.P.price z).low_iso y (Graph.Rep.isoAt g j))⟩

variable [MoritaLaw] [SealLaw] [IsIso u]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]


lemma At.cord_slide (s : A.Acoustic m) (c : L.Clear m W.P.price)
    {F : V.C ⟶ W.C} (f : L.Access V.P.price W.P.price F.rep)
    {e : Performance V.C N} {t : Performance W.C N} (x : V.Festive e) (y : W.Festive t)
    {b : A.seed.Carriage N}
    (p : b.Rides k.trace e.action) (q : b.Rides (k.post F.h).trace t.action) :
    e.action.DSlide t.action F := by
  let g := h.gen.some
  have aud : Audible ((A.gen m).post u.h) (L.Access V.P.price W.P.price) := by
    have := show u.rep.h.IsEquivalence from inferInstanceAs u.h.IsEquivalence
    exact (s.audible c).post u.rep (fun _ => (Access.shows h.runs).comp)
  exact (aud.move e t (OverAF.basic F.rep) (fun a => (x.access a).comp f)
    (fun a => f.comp (y.access a))
    ((p.rep g).tune (q.rep (Graph.Rep.isoPost g F.h))).some).nonempty

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
