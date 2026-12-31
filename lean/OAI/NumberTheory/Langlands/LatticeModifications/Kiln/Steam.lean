module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rental
public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Offer

/-!
# Steam estimates on actual ordinary windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open Supply Vacuum Dust
open Filter Topology
open scoped Ac

section joint

variable (A : Mirror.Gear) (b : Book A.N Badge) (r : RateCard)

def Small {X : A.N} (P : A.c.Cut X) (d : ℝ) : Prop :=
  A.c.size (⊤ : A.c.Cut X) - A.c.size P ≤ d

def Fog (X Y : Badges) (e t h : ℝ) : Prop :=
  ∀ (E : A.N), A.c.rank E = 1 →
    ∀ P : A.c.Cut (b.v Y ⊗ₒ E), A.g.Slim h P → Small A P (h*r.unit Y*t) →
      A.g.SlimHall h (b.mul X Y (X ∪ Y)) P (e*r.unit X)

def Cloud {n : ℕ} (X : Badges) (Y Z : Fin n → Badges) (e t h : ℝ) : Prop :=
  ∀ (E : A.N), A.c.rank E = 1 →
    ∀ P : ∀ j, A.c.Cut (b.v (Z j) ⊗ₒ E), (∀ j, A.g.Slim h (P j)) →
      (∀ j, Small A (P j) (h*r.unit X*t)) →
        A.g.SlimRow h (fun j => b.mul (Y j) (Z j) X)
          (fun j => r.unit X / (n * r.unit (Y j))) P (e*r.unit X)

end joint

abbrev Volume := ℕ → (Col → ℝ) → ℝ

def curve (v : Volume) (s : ℕ) (L : Face) (a : ℝ) : ℝ :=
  v s (ray L a)

def Used (S : Shelf) (X : Badges) : Prop :=
  (∃ s, S.Unary s X) ∨ S.Multi X

variable {I : Type}

structure Steam (U : UFrame I) (S : Shelf) (D : Dial) (r : I → RateCard)
    (A : I → Mirror.Gear) (m : ∀ i, Mill (A i).N Badge) (v : Volume) : Prop where
  speed {x y : Badge} :
    x ∈ S.inventory → y ∈ S.inventory → x.slot = y.slot → S.slower x y →
      Tendsto (fun i => (r i).rate x / (r i).rate y) U.f (𝓝 0)
  rank {s X} : S.Unary s X →
    Tendsto (fun i => (A i).c.rank ((m i).b.v X) / (r i).unit X) U.f
      (𝓝 (v s (width X)))
  bound {R X} : 0 < R → Used S X → UpTo R X →
    ∀ᶠ i in U.f, (A i).c.rank ((m i).b.v X) / (r i).unit X ≤ D.bound R
  curve_law {s L c a g} :
    S.Fee s L c a g → D.CurveLaw (curve v s L)
  emit {s X j} : S.Unary s X → S.Unary s j → S.Lags j X → Disjoint X j →
    AtMost U (fun i => (A i).c.counter.loss ((m i).emit X (X ∪ j) {j} j false) /
      (r i).unit X) 0
  cube {s X} {j : Fin D.size → Badges} : S.Square s X j →
    AtMost U (fun i => ((m i).square X (Finset.univ.image j) j).null (A i).c.counter /
      (r i).unit X) (v s (width X))
  ice {s L c a g} : S.Fee s L c a g → ∀ δ > 0,
    ∀ᶠ i in U.f, Ice (A i).g (m i).b (curve v s L) c a g ((r i).unit c.A) (A i).c.W δ ⊤
  coal {s L c a g} : S.Fee s L c a g → ∀ y ∈ c.G, ∀ δ > 0,
    ∀ᶠ i in U.f, Coal (A i).g (m i).b (curve v s L) c y a g ((r i).unit c.A) δ
  frost {R ε b s L c a g X} :
    0 < R → 0 < ε → 0 < b →
    S.Fee s L c a g → S.Unary s X → S.Appends L c X →
    a ≤ R → UpTo R X → b ≤ a - c.G.card*g →
    ∀ δ > 0, ∀ᶠ i in U.f, Slabs (A i).g fun h =>
      Frost (A i).g (m i).b (curve v s L) c X a g ((r i).unit c.A) h δ
        ((r i).unit X) ε (D.tol R ε b)
  trim {R ε δ X Y} :
    0 < R → 0 < ε → 0 < δ →
    S.Multi X → S.Multi Y → Disjoint X Y → S.Lags Y X →
    UpTo R (X ∪ Y) → Fat δ Y →
    ∀ᶠ i in U.f, Slabs (A i).g
      (Fog (A i) (m i).b (r i) X Y ε (D.tol R ε δ))
  bank {R ε δ} : 0 < R → 0 < ε → 0 < δ →
    ∀ n, D.count R ε δ ≤ n →
    ∀ X (Y Z : Fin n → Badges), S.Bank X Y Z → UpTo R X →
    ∀ t, ((t = 0 ∧ ∀ j, ∃ w : ℝ, 0 < w ∧ UpTo w (Z j) ∧ Fat (w/2) (Z j)) ∨
      (t = D.tol R ε δ ∧ ∀ j, Fat δ (Z j))) →
    ∀ᶠ i in U.f, Slabs (A i).g
      (Cloud (A i) (m i).b (r i) X Y Z ε t)

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
