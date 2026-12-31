module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Tow

/-!
# Narrowness from closed recut ambiguity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space} {D : Setting R}

private lemma cg {A : R.Alg} [PerfectRing A R.p] {u v : Inspector S A} (e : u = v)
    {i h k} : u.marker (𝟙 A) i h = v.marker (𝟙 A) i k := by
  cases e; rfl

lemma badge_unique {A : R.Alg} [PerfectRing A R.p] {x y : Badge S A}
    (e : x.inspector = y.inspector) : x = y := by
  refine Badge.ext (congrArg Inspector.x e) (funext fun i => ?_)
  rw [← R.ratMap_id (x.g i), ← R.ratMap_id (y.g i)]
  exact cg (h := ⟨_,(x.mark i).map _⟩) (k := ⟨_,(y.mark i).map _⟩) e

namespace Tow
variable (w : Tow S S')

def Functional : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    ⦃a : Badge S (CommAlgCat.of R.k K)⦄ ⦃c c'⦄,
    w.dot c a → w.dot c' a → c.data = c'.data → c = c'

def Closing (T' : Trait S') : Prop :=
  ∀ ⦃b : Bar R⦄ ⦃x y z⦄, w.rel b.t x y → w.rel b.t x z →
    ∃ (p : S'.Actor ⊤ b.v.R) (h : p.Fits (T'.input.app b.t)),
      h.act y = z ∧ ∀ c a, w.dot c a → w.dot (c.act _ (Bar.landed h)) a

variable {w} [ClearSky R]
lemma Functional.stars (f : w.Functional)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    {i : Inspector S (CommAlgCat.of R.k K)} {j j'}
    (e : w.current.star i j) (e' : w.current.star i j')
    {p : S'.Actor ⊤ (CommAlgCat.of R.k K)} (h : p.Fits 0)
    (m : ∀ c a, w.dot c a → w.dot (c.act p h) a)
    (k : h.act j.x = j'.x) : h.actInspector j = j' := by
  rcases w.paired e' with ⟨a,c,g,rfl,rfl⟩ | d
  · rcases w.paired e with ⟨_,_,t,u,rfl⟩ | d
    · obtain rfl := badge_unique u
      rw [← Badge.act_inspector, f (m _ _ t) g k]
    · exact (d.1 ⟨a,rfl⟩).elim
  exact (d.2.uniq k.symm).symm

lemma Closing.narrow (C : w.Closing T') (f : w.Functional) :
    Narrow w.current T' := by
  intro b r s t e e'
  obtain ⟨p,h,k,m⟩ := C e.1 e'.1
  refine ⟨p,h,k,f.stars e.2 e'.2 (Bar.landed h) m ?_⟩
  rw [← s.match_x,← t.match_x,← k,h.map_act]
  exact Actor.Fits.act_congr _ (b.stop T').symm

omit [ClearSky R] in
lemma closing_one (g : ∀ ⦃b : Bar R⦄ ⦃x y z⦄, w.rel b.t x y → w.rel b.t x z → y = z) :
    w.Closing T' := by
  intro b x y z e f
  refine ⟨1,Actor.fits_one _, (Actor.Fits.act_one ..).trans (g e f), fun c a m => ?_⟩
  rw [Badge.act_congr (b' := c) (a' := 1) (h' := Actor.fits_one _) rfl (map_one _),
    Badge.act_one]
  exact m
end Tow
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
