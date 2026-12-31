module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.Branch.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {D : Setting R}

open Space Shape MulOpposite

/-- Slots geometrically markable. -/
def rainBasic (P : Prism R.k) (x : S.atlas ⊤ P.R) : Set R.I :=
  {i | ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R), S.Markable ((S.atlas ⊤).map φ x) i}

lemma rainBasic_map (P Q : Prism R.k) (φ : P.R ⟶ Q.R) (x : S.atlas ⊤ P.R) :
    rainBasic Q ((S.atlas ⊤).map φ x) = rainBasic P x := by
  ext i
  constructor
  · rintro ⟨T,a,h⟩
    exact ⟨T,φ ≫ a, by rwa [map_comp]⟩
  · rintro ⟨T,a,h⟩
    obtain ⟨Q',b,c,e,-⟩ := Q.extends_prime φ a T.star
      ((P.star_eq _).trans (P.star_eq _).symm)
    exact ⟨Q',b,by rw [← map_comp,e,map_comp]; exact h.map c⟩

/-- Same partial Stone plaque point. -/
def Cohue (U : Subgroup R.JAll) (d d' : D.Stone) : Prop :=
  ∀ s : Set D.Stone, IsClopen s → (∀ j ∈ U, ∀ x, op j • x ∈ s ↔ x ∈ s) →
    (d ∈ s ↔ d' ∈ s)

/-- Branch for bounded-truncated markers, possibly a subset of slots. -/
structure Clasp (S : Shape R) where
  l : ℕ
  Z : Space R.k
  f : Z ⟶ S.atlas l
  act : (S.gd l).Action f
  U : Subgroup R.JAll
  /-- Compatibility with the partial markers on the branch.
  Formally used in the context where bases are already assumed compatible. -/
  rel (P : Prism R.k) : Inspector S P.R → Z P.R → Prop

namespace Clasp

variable (c : Clasp S) {O H : Screen D S}

def since (H : Screen D S) (h : (c.l : ℕ∞) ≤ H.level) : H.sp ⟶ S.atlas c.l :=
  H.spBase ≫ S.forget h

abbrev site (H : Screen D S) (h : (c.l : ℕ∞) ≤ H.level) :=
  pb (c.since H h) c.f

/-- `H` has been refined from `O`. On its PB with the marker branch, there is an
equivariant locally constant color. Each color represents one partial plaque that
suffices to witness reachability even with a prescribed lift of the full atlas data. -/
structure Amber (O H : Screen D S) (h : (c.l : ℕ∞) ≤ H.level) (g : H.toLayer.Map O.toLayer) where
  color : (c.site H h).Pt → D.Stone
  lc : IsLocallyConstant color
  act {A : R.Alg} (y w : c.site H h A)
    (a : S.Actor H.level A) (ha : a.Fits 0)
    (v : (S.gd c.l).arr A) (hv : v.actor = Actor.lower h a)
    (hw₁ : H.spAct.act a y.1.1 ha = w.1.1) (e)
    (hw₂ : c.act.act v y.1.2 e = w.1.2) (t) :
      color (point w t) = color (point y t)
  hit (P : Prism R.k) (x : S.atlas ⊤ P.R) (y : c.site H h P.R)
    (hy : (S.forget le_top).app x = H.spBase.app y.1.1) :
    ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R) (i : Inspector S Q.R) (d : D.Stone),
      i.x = (S.atlas ⊤).map φ x ∧ c.rel Q i (c.Z.map φ y.1.2) ∧
      Cohue c.U d (color (point y P.star)) ∧
      O.reading.pick i d = O.sp.map φ (g.sp.app y.1.1)

def Captures : Prop :=
  ∀ {D : Setting R} (O : Screen D S), O.Valid →
  ∃ (I : Screen D S) (hI : (c.l : ℕ∞) ≤ I.level), I.Valid ∧
    ∀ (H : Screen D S) (f : H.toLayer.Map I.toLayer) (g : H.toLayer.Map O.toLayer),
      f.Reads H.reading I.reading → g.Reads H.reading O.reading →
      Nonempty (c.Amber O H (hI.trans f.le) g)

structure Firm (B : Set R.I) : Prop where
  branch : Branch c.f
  cover (P : Prism R.k) (x : S.atlas ⊤ P.R) (hx : B ⊆ rainBasic P x) :
    ∃ (Q : Prism R.k) (φ : P.R ⟶ Q.R) (z : c.Z Q.R),
      (S.forget le_top).app ((S.atlas ⊤).map φ x) = c.f.app z
  captures : c.Captures


section Locus
variable (O : Screen D S) (h : (O.level : ℕ∞) ≤ c.l)

abbrev markedSpace (h : (O.level : ℕ∞) ≤ c.l) :=
  pb O.spBase (c.f ≫ S.forget h)

structure Spark (δ : D.Stone) (P : Prism R.k) (y : c.markedSpace O h P.R)
    (i : Inspector S P.R) (d : D.Stone) : Prop where
  low : (S.forget le_top).app i.x = c.f.app y.1.2
  rel : c.rel P i y.1.2
  hue : Cohue c.U d δ
  pick : O.reading.pick i d = y.1.1

def locus (δ : D.Stone) : Set (c.markedSpace O h).Pt :=
  {p | ∃ P y i d, c.Spark O h δ P y i d ∧ point y P.star = p}

def stratum (B : Set R.I) (δ : D.Stone) : Set (c.markedSpace O h).Pt :=
  {p | ∃ P y i d, c.Spark O h δ P y i d ∧ point y P.star = p ∧ rainBasic P i.x = B}

lemma stratum_subset (B δ) : c.stratum O h B δ ⊆ c.locus O h δ := by
  rintro _ ⟨P,y,i,d,s,e,-⟩
  exact ⟨P,y,i,d,s,e⟩


/-- The `locus` accessor for each atom is open, invariant and upper semicontinuous.
Neighborhood can be taken a partial plaque. -/
structure Taut : Prop where
  isOpen (δ) : IsOpen (c.locus O h δ)
  stable (δ) {A : R.Alg} (y w : c.markedSpace O h A)
    (v : (S.gd c.l).arr A)
    (ha) (hw₁ : O.spAct.act (Actor.lower h v.actor) y.1.1 ha = w.1.1)
    (e) (hw₂ : c.act.act v y.1.2 e = w.1.2) (t) :
      point y t ∈ c.locus O h δ → point w t ∈ c.locus O h δ
  near (δ) : ∃ s : Set D.Stone, IsClopen s ∧ δ ∈ s ∧
    (∀ j ∈ c.U, ∀ x, op j • x ∈ s ↔ x ∈ s) ∧
    ∀ δ' ∈ s, c.locus O h δ' ⊆ c.locus O h δ ∧
      ∀ B, c.stratum O h B δ' ⊆ c.stratum O h B δ


/-- Determination by label and branch: section landing on that label's locus,
identifying it functorially with branch. -/
structure Choice (δ : D.Stone) where
  pick : c.Z ⟶ O.sp
  over : pick ≫ O.spBase = c.f ≫ S.forget h
  act {A : R.Alg} (v : (S.gd c.l).arr A) (z : c.Z A) (e ha) :
    pick.app (c.act.act v z e) = O.spAct.act (Actor.lower h v.actor) (pick.app z) ha
  eq_iff {A : R.Alg} (y : c.markedSpace O h A) :
    pick.app y.1.2 = y.1.1 ↔ ∀ t, point y t ∈ c.locus O h δ

def Singleton : Prop := ∀ δ, Nonempty (c.Choice O h δ)

end Locus

end Clasp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
