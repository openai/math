module

public import OAI.NumberTheory.Langlands.AG.Couple
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowPost

/-!
Coordinate foliations
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
variable {G : Ground} [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [FlatBasic G.k] [G.Basis]
variable {U X Y Z : Space G.k} {σ ι κ : Type} [Fintype ι] [Fintype κ]

def Leaf (x : AbsOp X) (f : U ⟶ X) (z : U ⟶ G.meadow σ) (p : ι → σ) : Prop :=
  Coupled x (G.meadowOp ι) f (z ≫ meadow.reindex p)

namespace Leaf
variable {x : AbsOp X} {y : AbsOp Y} {f : U ⟶ X}
variable {z : U ⟶ G.meadow σ} {p : ι → σ} {q : κ → σ}

lemma box {τ : Type} [Fintype τ] {u : ι → τ} {v : κ → τ}
    {a : Z ⟶ X} {b : Z ⟶ Y} {g : U ⟶ Z} {w : τ → σ}
    (r : Rect a b) (e : Function.Bijective (Sum.elim u v))
    (s : Leaf x (g ≫ a) z (w ∘ u)) (t : Leaf y (g ≫ b) z (w ∘ v)) :
    Leaf (boxOp r x y) g z w := by
  rw [Leaf, G.meadow_split e]
  exact Coupled.box _ _ s t

lemma pair {a : Z ⟶ X} {b : Z ⟶ Y} {g : U ⟶ Z}
    (r : Rect a b)
    (s : Leaf x (g ≫ a) z p) (t : Leaf y (g ≫ b) z q) :
    Leaf (boxOp r x y) g z (Sum.elim p q) :=
  box (u:=Sum.inl) (v:=Sum.inr) r (by convert Function.bijective_id using 1; ext (_|_) <;> rfl) s t

omit [G.Basis] [Fintype ι] in
lemma comp (s : Leaf x f z p) {h : X ⟶ Y} {g : U ⟶ Y}
    (t : Canvas y x h) (e : f ≫ h = g) : Leaf y g z p := by
  obtain ⟨_,_,_,_,_,a,b,rfl,c⟩ := s
  exact ⟨_,_,_,_,_,t.comp a,b,e,c⟩

omit [FlatBasic G.k] [G.Basis] [Fintype ι] in
lemma rep (s : Leaf x f z p) : BRep (toPt X) := by
  obtain ⟨_,_,_,_,_,a,_⟩ := s
  exact a.rep

lemma seed (s : Leaf x f z p) [Fintype σ]
    (e : Function.Bijective p) {u : AbsOp U} (c : Canvas (G.meadowOp σ) u z) : Canvas x u f :=
  Coupled.use s ((G.meadow_rename _ e).comp c)

omit [G.Basis] [Fintype ι] in
lemma openCoord {h : X ⟶ G.meadow ι} (t : Canvas (G.meadowOp ι) x h)
    (e : f ≫ h = z ≫ meadow.reindex p) : Leaf x f z p :=
  ⟨_,_,_,_,_,.ident t.rep',t,rfl,e⟩

lemma meadow (z : U ⟶ G.meadow σ) (p : ι → σ) :
    Leaf (G.meadowOp ι) (z ≫ meadow.reindex p) z p :=
  openCoord (.ident (G.meadow_strong _).rep) rfl

open Classical in
lemma tuple {I : Type} [Fintype I] {T : I → Space G.k} {x : ∀ i, AbsOp (T i)}
    {E : I → Type} [∀ i, Fintype (E i)] {g : U ⟶ Space.pi T} (p : ∀ i, E i → σ)
    (s : ∀ i, Leaf (x i) (g ≫ pi.π T i) z (p i)) :
    Leaf (Op.tuple x) g z (fun a : Sigma E => p _ a.2) := by
  cases isEmpty_or_nonempty I with
  | inl h =>
    let q : G.meadow (Sigma E) ⟶ Space.pi T := pi.lift isEmptyElim
    exact ((tuple_empty x).continue (g:=q) G.meadow_empty).coupled (pi.hom_ext isEmptyElim)
  | inr h =>
    let i := Classical.choice h
    rw [tuple_peel x i rfl (fun j => (s j).rep)]
    refine box (u:=Sigma.mk i) (v:=fun a : Σ j : wide.Tail i, E j => ⟨_,a.2⟩)
      _ ?_ (s i) (tuple (I:=wide.Tail i) (fun j => p j) (fun j => s j))
    constructor
    · rintro (a|⟨⟨j,hj⟩,a⟩) (b|⟨⟨l,hl⟩,b⟩) h
      · cases h; rfl
      · exact (hl (congrArg Sigma.fst h.symm)).elim
      · exact (hj (congrArg Sigma.fst h)).elim
      · change (⟨j,a⟩ : Sigma E) = ⟨l,b⟩ at h
        cases h; rfl
    · rintro ⟨j,a⟩
      by_cases e : j = i
      · subst j; exact ⟨.inl a,rfl⟩
      · exact ⟨.inr ⟨⟨j,e⟩,a⟩,rfl⟩
termination_by Nat.card I
decreasing_by exact wide.tail_lt _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Leaf
