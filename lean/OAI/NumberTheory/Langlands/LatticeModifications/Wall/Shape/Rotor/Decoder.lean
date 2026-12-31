module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo

/-!
# One-slot rotor: reindex inspectors

Patch inverse halo transport of badges along the marked locus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
open CategoryTheory AG Space
variable {R : Roster} {S : Shape R} (r : S.Rotor)

structure Decoder where
  back ⦃A : R.Alg⦄ [PerfectRing A R.p] (c : Badge r.dst A) : Badge S A
  halo ⦃A : R.Alg⦄ [PerfectRing A R.p] (c) : r.Halo c (back (A := A) c)
  onto ⦃A : R.Alg⦄ [PerfectRing A R.p] : Function.Surjective (back (A := A))
  map ⦃A B : R.Alg⦄ [PerfectRing A R.p] [PerfectRing B R.p] (c) (f : A ⟶ B) :
    (back c).map f = back (c.map f)
  smul ⦃A : R.Alg⦄ [PerfectRing A R.p] (c : Badge r.dst A) (j : R.JAll) :
    back (j • c) = j • back c
  act ⦃A : R.Alg⦄ [PerfectRing A R.p] (c : Badge r.dst A) (a h) :
    back (c.act a h) = (back c).act _ (r.symm.zero_fits h c.data)

namespace Decoder

variable {r} (d : r.Decoder) {A B C : R.Alg} [PerfectRing B R.p]

lemma data (c : Badge r.dst B) :
    (d.back c).data = (r.symm.matrix ⊤).app c.data := by
  rw [(d.halo c).matrix, matrix_left]

def asked (y : Inspector S A) (f : A ⟶ B)
    (h : ∀ i, S.Markable ((S.atlas ⊤).map f y.x) i) : Badge S B :=
  ⟨_,_,fun i => y.mark _ i (h i)⟩

lemma asked_map [PerfectRing C R.p] (y : Inspector S A)
    (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (e : f ≫ g = k) (h h') :
    (asked y f h).map g = asked y k h' := by
  subst k
  exact Badge.ext (((S.atlas ⊤).map_comp f g y.x).symm)
    (funext fun i => y.natural f g _ rfl i _ _)

lemma asked_act (y : Inspector S A) (f : A ⟶ B) (a) (ha : Actor.Fits a 0) (h h') :
    (asked y f h).act _ (ha.map_zero f) = asked (ha.actInspector y) f h' :=
  Badge.ext (ha.map_act_zero ..).symm rfl

variable [Subsingleton R.I]

include d in
lemma request (x : Inspector r.dst A) (f : A ⟶ B) (i)
    (h : S.Markable ((S.atlas ⊤).map f ((r.symm.matrix ⊤).app x.x)) i) :
    ∀ j, r.dst.Markable ((r.dst.atlas ⊤).map f x.x) j := by
  rw [← (r.symm.matrix _).naturality] at h
  obtain ⟨g,m⟩ := h
  let b : Badge S B := ⟨_, fun _ => g, fun j => (Subsingleton.elim i j) ▸ m⟩
  obtain ⟨c,w⟩ := d.onto b
  have : c.data = (r.dst.atlas ⊤).map f x.x := by
    rw [(d.halo c).matrix, w]; exact r.matrix_right ..
  rw [← this]
  exact fun j => ⟨_, c.mark j⟩

def pull (x : Inspector r.dst A) : Inspector S A where
  x := (r.symm.matrix ⊤).app x.x
  marker f i h := (d.back (asked x f (d.request x f i h))).g i
  mark f i h := by
    let c := asked x f (d.request x f i h)
    have m := (d.back c).mark i
    rw [d.data] at m
    exact (r.symm.matrix ⊤).naturality f x.x ▸ m
  natural f g k e i h h' := by
    let c := asked x f (d.request x f i h)
    exact congrArg (fun b => b.g i)
      ((d.map c g).trans (congrArg (fun z => d.back z)
        (asked_map x f g k e (d.request x f i h) (d.request x k i h'))))

omit [PerfectRing B R.p] [Subsingleton R.I] in
lemma asked_comp [PerfectRing C R.p] (y : Inspector S A)
    (f : A ⟶ B) (g : B ⟶ C) (h h') :
    asked y (f ≫ g) h = asked (y.map f) g h' := by
  unfold asked
  rw [Badge.mk.injEq]
  exact ⟨(S.atlas ⊤).map_comp f g y.x, rfl⟩

omit [PerfectRing B R.p] in
lemma map_pull (x : Inspector r.dst A) (f : A ⟶ B) :
    (d.pull x).map f = d.pull (x.map f) := by
  refine Inspector.ext ((r.symm.matrix ⊤).naturality f x.x).symm (fun g i h h' => ?_)
  have m : S.Markable ((S.atlas ⊤).map (f ≫ g) ((r.symm.matrix ⊤).app x.x)) i := by
    rw [Space.map_comp]
    exact h
  have e : asked x (f ≫ g) (d.request x _ _ m) = asked (x.map f) g (d.request (x.map f) _ _ h') :=
    asked_comp ..
  exact congrArg (fun b => (d.back b).g i) e

lemma pull_smul (x : Inspector r.dst A) (j : R.JAll) :
    d.pull (j • x) = j • d.pull x :=
  Inspector.ext rfl (fun f i h _ =>
    congrArg (fun b => b.g i) (d.smul (asked x f (d.request x f i h)) j))

lemma pull_act (x : Inspector r.dst A) (a) (ha : Actor.Fits a 0) :
    d.pull (ha.actInspector x) = (r.symm.zero_fits ha x.x).actInspector (d.pull x) := by
  refine Inspector.ext (r.symm.matrix_zero ha x.x) (fun f i h h' => ?_)
  have ms : S.Markable ((S.atlas ⊤).map f ((r.symm.matrix ⊤).app x.x)) i := by
    change S.Markable ((S.atlas ⊤).map f ((r.symm.zero_fits ha x.x).act _)) i at h'
    rwa [Actor.Fits.map_act_zero, markable_act] at h'
  let c := asked x f (d.request x f i ms)
  have e := d.act c _ (ha.map_zero f)
  have w : c.act _ (ha.map_zero f) =
      asked (ha.actInspector x) f (d.request (ha.actInspector x) f i h) :=
    asked_act ..
  rw [w] at e
  have u := congrArg (fun b => b.g i) e
  rw [Badge.act_g, show r.symm.actor c.data _ = _ from r.symm.actor_map f x.x a] at u
  exact u

lemma pull_badge [PerfectRing A R.p] (c : Badge r.dst A) :
    d.pull c.inspector = (d.back c).inspector :=
  Inspector.ext (d.data c).symm (fun f i _ _ => congrArg (fun b => b.g i) (d.map c f).symm)

end Decoder

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
