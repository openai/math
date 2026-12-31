module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Fog

/-!
# Recuts of frames produce currents on inspected rays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space} {D : Setting R}

/-- Raw frame relation at any parameter + dot criterion relating badges. -/
structure Tow (S S' : Shape R) where
  rel : ∀ {A}, R.Coord A → S.atlas ⊤ A → S'.atlas ⊤ A → Prop
  dot : ∀ {A}, Badge S' A → Badge S A → Prop

namespace Tow
variable (w : Tow S S')

def current : Current S S' :=
  let star {A : R.Alg} (i : Inspector S A) (j : Inspector S' A) :=
    w.rel 0 i.x j.x ∧
      ((∃ b b', w.dot b' b ∧ i = b.inspector ∧ j = b'.inspector) ∨ (Dark i ∧ Dark j))
  { star := star
    link := fun {b} r s => w.rel b.t r.x s.x ∧ star r.i s.i
    red := fun _ _ _ => And.right }

lemma paired : Paired w.current w.dot := by
  intro _ _ _ _ _ _ _ e
  exact e.2

structure Even : Prop where
  pass ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (a : Badge S (CommAlgCat.of R.k K)) (y) :
    w.rel 0 a.data y → ∃ c, w.dot c a ∧ c.data = y
  back ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (c : Badge S' (CommAlgCat.of R.k K)) (x) :
    w.rel 0 x c.data → ∃ a : Badge S _, a.data = x
  lands {b : Bar R} {x y} : w.rel b.t x y →
    w.rel 0 ((S.atlas ⊤).map b.red x) ((S'.atlas ⊤).map b.red y)

structure Carries (P : Portico M N src) : Prop where
  special ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : M.port src (CommAlgCat.of R.k K)) (x : S.atlas ⊤ (CommAlgCat.of R.k K)) :
    M.special.base.app ((M.gate src).app u) = (S.forget le_top).app x →
    ∃ y, w.rel 0 x y ∧ N.special.base.app (P.sp.app u) = (S'.forget le_top).app y
  ray {b : Bar R} (u : U b.v.R) (x : S.atlas ⊤ b.v.R) :
    M.flexBase.app (src.app u) = b.t → projects M (src.app u) x →
    ∃ y, w.rel b.t x y ∧ projects N (P.tgt.app u) y

variable {w} [ClearSky R]

lemma Even.star (e : w.Even)
    ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    {i : Inspector S (CommAlgCat.of R.k K)} {y} (g : w.rel 0 i.x y) :
    ∃ j, w.current.star i j ∧ j.x = y := by
  by_cases h : Dark i
  · obtain ⟨j,rfl⟩ := visible y
    exact ⟨j,⟨g,.inr ⟨h,fun ⟨b,f⟩ => h (e.back b i.x (f.symm ▸ g))⟩⟩,rfl⟩
  obtain ⟨a,rfl⟩ := bright i h
  obtain ⟨b,q,rfl⟩ := e.pass a y g
  exact ⟨b.inspector,⟨g,.inl ⟨a,b,q,rfl,rfl⟩⟩,rfl⟩

lemma Even.link (e : w.Even)
    {b : Bar R} {r : Ray S b} {y} (g : w.rel b.t r.x y) :
    ∃ s, w.current.link r s ∧ s.x = y := by
  have h := e.lands g
  rw [r.match_x] at h
  obtain ⟨j,f,k⟩ := e.star h
  exact ⟨⟨y,j,k.symm⟩,⟨g,f⟩,rfl⟩

lemma Carries.runs {P : Portico M N src} (h : w.Carries P) (e : w.Even) :
    Runs w.current P where
  special := by
    intro _ _ _ _ _ u i g
    obtain ⟨_,l,k⟩ := h.special u i.x g
    obtain ⟨j,f,rfl⟩ := e.star l
    exact ⟨j,f,k⟩
  ray u r t g := by
    obtain ⟨_,l,k⟩ := h.ray u r.x t g
    obtain ⟨s,f,rfl⟩ := e.link l
    exact ⟨s,f,k⟩
end Tow
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
