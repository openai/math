module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Bind
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Post.Recipe

/-!
# Bringing leaves together in a post

Each leaf travels individually to the same post, through all
sufficiently high cells there. To compare a finite set, just intersect
these conditions to use a single cell.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT.Post

open AG Mint Filter Ordnance Setting Lab Plaques
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ α β : Type} [Finite σ] [Finite τ] {X Y : Node R.k}
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

structure Loaded (Q : Post B τ β Y) (j : ℕ) (η : Y.E) (y : B.D.Dye β)
    (f : Chord A σ B τ) (u : Leaf A σ) : Prop where
  ok : Q.Ok y
  later : ∀ᶠ i in Q.soon, ∃ r : Q.Recipe j η i, Bind f u (r.leaf y)

def Ships (P : Post A σ α X) (Q : Post B τ β Y)
    (j : ℕ) (ξ : X.E) (η : Y.E) (f : Chord A σ B τ)
    (t : A.D.Dye α → B.D.Dye β → Prop) :=
  ∀ ⦃x y⦄, P.Ok x → Q.Ok y → t x y →
    ∀ ⦃i⦄ (r : P.Recipe j ξ i), Q.Loaded j η y f (r.leaf x)

def Tunes (Q : Post B τ β Y) (b : B.ChartBook τ)
    (j : ℕ) (ξ η : Y.E) (m : Interval) :=
  ∀ ⦃y⦄, Q.Ok y → ∀ ⦃i⦄ (r : Q.Recipe j ξ i) (s : Q.Recipe j η i),
    Duet b (.refl ..) (.refl ..) m (r.leaf y) (s.leaf y)

def Mixes (Q : Post B τ β Y) (b : B.ChartBook τ)
    (j : ℕ) (ξ η ζ : Y.E) (z : ℂ) :=
  ∀ ⦃y⦄, Q.Ok y → ∀ ⦃i⦄ (r : Q.Recipe j ξ i) (s : Q.Recipe j η i) (t : Q.Recipe j ζ i),
    Leaf.Mix b (r.leaf y) (s.leaf y) z (t.leaf y)

variable {P : Post A σ α X} {Q : Post B τ β Y}
    {j : ℕ} {ξ : X.E} {η ζ γ : Y.E}
    {x : A.D.Dye α} {y : B.D.Dye β} {b : B.ChartBook τ}
    {f : Chord A σ B τ}

lemma Ships.relay {t} (h : P.Ships Q j ξ η f t) (s : P.soon.NeBot)
    {u} (p : P.Loaded j ξ x (.refl ..) u)
    (ok : Q.Ok y) (r : t x y) :
    Q.Loaded j η y f u := by
  obtain ⟨_,v,hv⟩ := p.later.exists
  constructor
  · exact ok
  filter_upwards [(h p.ok ok r v).later] with i
  rintro ⟨z,hz⟩
  exact ⟨z,hz.after hv⟩

lemma Tunes.duet {m} (h : Q.Tunes b j η ζ m) (s : Q.soon.NeBot)
    {ρ : Type} [Finite ρ] {g : Chord B ρ B τ}
    {u v} (p : Q.Loaded j η y f u) (q : Q.Loaded j ζ y g v) :
    Duet b f g m u v := by
  obtain ⟨_,⟨r,hr⟩,w,hw⟩ := (p.later.and q.later).exists
  exact (h p.ok r w).of_bind hr hw

lemma Mixes.mix {z} (h : Q.Mixes b j η ζ γ z) (s : Q.soon.NeBot)
    {u v w} (p : Q.Loaded j η y (.refl ..) u)
    (q : Q.Loaded j ζ y (.refl ..) v)
    (r : Q.Loaded j γ y (.refl ..) w) :
    Leaf.Mix b u v z w := by
  obtain ⟨_,⟨i,hi⟩,⟨k,hk⟩,l,hl⟩ := (p.later.and (q.later.and r.later)).exists
  exact (h p.ok i k l).of_bind hi hk hl

end WT.Post
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
