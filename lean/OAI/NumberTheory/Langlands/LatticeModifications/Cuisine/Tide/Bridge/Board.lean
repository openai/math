module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Skiff
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Bridge: across formation tours via anchored Skiffs. Descent of Live recipe backing high inlay.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

namespace Bridge
variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}
variable {q : Qty} {w : I → Qty} {d : I → Marker} {c : ℝ}
variable {a : Batch x.M.N} {b : Batch y.M.N}
variable {a' : Batch x.M.N} {b' : Batch y.M.N}
variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)

variable {r : Chest x Z} {r' : Chest y Z}
variable {W W' : Qty → Prop}


/-- Like Pass, but for all links. -/
def Board (G : Bridge B) (W : Qty → Prop) (r : Chest x Z) (r' : Chest y Z) :=
  ∀ {q a w d c b i}, W q → Ship x q a w d c → G.link a b i →
    ∀ z, Paints B.L B.R i (r.k q a z) (r'.k q b z)

include X in
theorem Board.pass {G : Bridge B} (p : G.Board W r r') :
    B.Pass W r r' := fun wh u v => p wh u (G.has (X.sound u) v)

include G X in
private lemma fades (u : Ship x q a w d c) (h : ¬ 0 < c) {i : B.Spot a b}
    (s : Sb (Value x a)) (t : Sb (Value y b)) :
    Paints B.L B.R i s t := by
  have z : len _ (B.R (Value y b)) = 0 := by
    rw [← (len _).iso i, G.left.len_eq, X.worth.price u]
    apply le_antisymm (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (X.pos u.white).le)
    rw [← X.worth.price u]
    apply (len _).nonneg
  have := sb_vanish z
  exact Subsingleton.elim _ _

variable [GeneralizedBooleanAlgebra Z]

include X Y

/-- Propagate matching subobjects rightwards along a Skiff, changing designated links. -/
private lemma propagate
    (L : Live y.hedge.st r' W) (wh : W q)
    {i} (w : Skiff x q c a a' i)
    {s t} (hs : G.link a b s) (ht : G.link a' b' t)
    {U : Sb (Value x a)} {z} (k : Paints B.L B.R s U (r'.k q b z)) :
    Paints B.L B.R t (i.hom.push U) (r'.k q b' z) := by
  obtain ⟨j,v,h⟩ := G.skiff X Y w hs ht
  have p := k.push G.left.exact G.right.exact h
  rwa [L.skiff wh v] at p

theorem board_of_buoy (m : Moored x)
    (L : Live x.hedge.st r W) (R : Live y.hedge.st r' W)
    (onBuoy : ∀ (t : Buoy I K), t.Valid x → W t.fare →
      ∃ b i, G.link (t.batch x) b i ∧
        ∀ z, Paints B.L B.R i (r.k t.fare (t.batch x) z) (r'.k t.fare b z)) :
    G.Board W r r' := by
  intro q a _ _ c _ _ wh u g z
  by_cases h : 0 < c
  · obtain ⟨t,v,rfl,_,w⟩ := m u h
    obtain ⟨_,_,j,k⟩ := onBuoy t v wh
    have p := G.propagate X Y R wh w j g (k z)
    rwa [L.skiff wh w] at p
  exact G.fades X u h _ _

variable {ink : Inlay x Z}

def Seeds (G : Bridge B) (W : Qty → Prop) (ink : Inlay x Z) (r' : Chest y Z) :=
  ∀ (t : Buoy I K), t.Valid x → W t.fare →
    ∃ b i, G.link (t.batch x) b i ∧
      ∀ z, Paints B.L B.R i (ink.k t z) (r'.k t.fare b z)

theorem board_of_backs (m : Moored x)
    (L : Live x.hedge.st r W) (R : Live y.hedge.st r' W)
    (b : Backs W ink r) (k : G.Seeds W ink r') :
    G.Board W r r' := by
  refine G.board_of_buoy X Y m L R (fun t v wh => ?_)
  simp_rw [← b t v wh]
  exact k t v wh

theorem exists_board (m : Moored x)
    (R : Live y.hedge.st r' W) (k : G.Seeds W ink r') :
    ∃ r, G.Board W r r' ∧ Backs W ink r := by
  have ex (q : Qty) (a : Batch x.M.N) (z : Z) :
      ∃ S : Sb (Value x a), W q → (∃ c, Carrier x q c a) →
        ∀ b i, G.link a b i → Paints B.L B.R i S (r'.k q b z) := by
    by_cases e : W q ∧ ∃ c, Carrier x q c a
    swap
    · exact ⟨⊥,fun wh u => False.elim (e ⟨wh,u⟩)⟩
    obtain ⟨wh,c,_,_,u⟩ := e
    by_cases h : 0 < c
    swap
    · exact ⟨⊥,fun _ _ _ _ _ => G.fades X u h _ _⟩
    obtain ⟨t,v,rfl,i,w⟩ := m u h
    obtain ⟨_,_,j,p⟩ := k t v wh
    exact ⟨i.hom.push (ink.k t z),
      fun _ _ _ _ g => G.propagate X Y R wh w j g (p z)⟩
  choose S paint using ex
  have board : G.Board W (Z := Z) ⟨S⟩ r' :=
    fun wh u g z => paint _ _ z wh ⟨_,_,_,u⟩ _ _ g
  refine ⟨_,board,fun t v wh z => ?_⟩
  obtain ⟨_,u⟩ := X.float v
  obtain ⟨_,_,g,p⟩ := k t v wh
  exact (p z).eq_of_eq G.left.faithful_one (board wh u g z) rfl

omit X Y [Serre.Available] [GeneralizedBooleanAlgebra Z] in
lemma stable_inv {C : Ac} [Abel C] [Measured C] {A : C} (i : IsoA A A) (S : Sb A)
    (h : i.hom.push S ≤ S) : i.inv.push S = S := by
  have e := (len_faithful _).sb_eq h ((len _).sb_push_monic i.hom_isIso.monic _)
  conv_lhs => rw [← e]
  rw [← Mor.seq_push, i.hom_inv, Mor.aid_push]

variable {G}

theorem Board.live (p : G.Board W r r') (white : ∀ q, W q → White x q)
    (R : Live y.hedge.st r' W) : Live x.hedge.st r W := by
  obtain ⟨fee,R,cont⟩ := R
  refine ⟨fun q z => X.rate Y q * fee q z, ⟨?_,?_⟩, ?_⟩
  · intro q a w d c wh u
    obtain ⟨_,_,g⟩ := G.full (X.sound u)
    simp only [← mul_assoc]
    exact (revenue_paints G.left G.right (p wh u g)).mpr (R.earns wh (G.ship X Y u g))
  · intro q a _ _ _ q' a' _ _ _ wh u wh' u' h e f z
    obtain ⟨b,_,g⟩ := G.full (X.sound u)
    obtain ⟨b',_,g'⟩ := G.full (X.sound u')
    obtain ⟨t,l,i,m,k⟩ := G.lift (X.sound u) (X.sound u') g g' f
    apply ((p wh u g z).push G.left.exact G.right.exact k).le_of_le G.left.faithful_one
      (p wh' u' g' z)
    have v := G.ship X Y u g
    have v' := G.ship X Y u' g'
    have h0 := R.sends wh v wh v le_rfl (.of_forall fun _ => le_rfl) t z
    rw [m] at h0
    rw [Mor.seq_push, stable_inv i _ h0]
    exact R.sends wh v wh' v' h (G.follow.tendsto.eventually e) l z
  · intro z
    exact (X.continuous.continuousOn.div Y.continuous.continuousOn
      (fun q h => (Y.pos (G.follow.white (white q h))).ne')).mul (cont z)

omit [GeneralizedBooleanAlgebra Z] in
theorem Board.switch (p : G.Board W r r')
    {N N'} (R : Switch y.hedge.st r' W False N')
    (sound : ∀ q a, N q a → Sound x a)
    (move : ∀ {q a b s}, N q a → G.link a b s → N' q b) :
    Switch x.hedge.st r W False N := by
  intro q a a' _ _ _ _ _ _ i wh u v w z
  obtain ⟨_,_,g⟩ := G.full (X.sound u)
  obtain ⟨_,_,g'⟩ := G.full (X.sound v)
  obtain ⟨_,w',k⟩ := G.current _ _ (sound q) move w g g'
  exact ((p wh u g z).push G.left.exact G.right.exact k).eq_of_eq G.left.faithful_one
    (p wh v g' z) (R wh (G.ship X Y u g) (G.ship X Y v g') w' z)

end Bridge

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
