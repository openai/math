module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Wake
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico

/-!
# A recut current on full rays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {S S' : Shape R} {T : Trait S} {T' : Trait S'}
  {O : Layer S} {O' : Layer S'} {M : Model O T} {N : Model O' T'}
  {U : Space R.k} {src : U ⟶ M.space} {D : Setting R}

/-- A correspondence on full atlas-rays, reducing to a special correspondence
on inspected data. -/
structure Current (S S' : Shape R) where
  star : ∀ {A}, Inspector S A → Inspector S' A → Prop
  link : ∀ {b : Bar R}, Ray S b → Ray S' b → Prop
  red ⦃b : Bar R⦄ ⦃r : Ray S b⦄ ⦃s⦄ : link r s → star r.i s.i

def Flows (c : Current S S') : Prop :=
  ∀ {b : Bar R} (r : Ray S b), ∃ s, c.link r s

def Narrow (c : Current S S') (T' : Trait S') : Prop :=
  ∀ ⦃b : Bar R⦄ ⦃r : Ray S b⦄ ⦃s t⦄, c.link r s → c.link r t → Wake T' s t

def projects (M : Model O T) {A} (x : M.space A) (u : S.atlas ⊤ A) : Prop :=
  O.base.app (M.map.app x) = (S.forget le_top).app u

def faces (M : Model O T) {A} (x : M.special.space A) (i : Inspector S A) : Prop :=
  M.special.base.app x = (S.forget le_top).app i.x

structure Runs (c : Current S S') (P : Portico M N src) : Prop where
  special ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : M.port src (CommAlgCat.of R.k K)) (i) :
    faces M ((M.gate src).app u) i → ∃ j, c.star i j ∧ faces N (P.sp.app u) j
  ray {b : Bar R} (u : U b.v.R) (r : Ray S b) :
    M.flexBase.app (src.app u) = b.t → projects M (src.app u) r.x →
    ∃ s, c.link r s ∧ projects N (P.tgt.app u) s.x

def Picks (c : Current S S') (P : Portico M N src)
    (p : Scan D O.reed) (q : Scan D O'.reed) : Prop :=
  ∀ ⦃K : Type⦄ [Field K] [Algebra R.k K] [IsAlgClosed K] [PerfectRing K R.p]
    (u : M.port src (CommAlgCat.of R.k K)) (i j d), c.star i j →
    M.special.map.app ((M.gate src).app u) = p.pick i d →
    faces N (P.sp.app u) j →
    P.top.app u = q.pick j d

structure Reads (c : Current S S') (P : Portico M N src)
    (p : Scan D O.reed) (q : Scan D O'.reed) : Prop where
  runs : Runs c P
  picks : Picks c P p q

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
