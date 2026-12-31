module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Shield
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair

/-!
# Separation by price of meet
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

section

variable {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G] {x y z : G}

lemma meet_sum_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y) ⊓ z ≤ x ⊓ z + y ⊓ z := by
  rw [inf_add]
  refine le_inf ?_ (inf_le_right.trans (le_add_of_nonneg_right (le_inf hy hz)))
  rw [add_inf]
  exact le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_left hx))

lemma meet_add (hx : |x| ⊓ |z| ≤ 0) (hy : |y| ⊓ |z| ≤ 0) :
    |x+y| ⊓ |z| ≤ 0 :=
  (inf_le_inf (abs_add_le ..) le_rfl).trans
    ((meet_sum_le (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)).trans (add_nonpos hx hy))

lemma meet_scaled (hx : |x| ⊓ |z| ≤ 0) {n : ℕ} (hy : |y| ≤ n • |x|) :
    |y| ⊓ |z| ≤ 0 := by
  apply (inf_le_inf hy le_rfl).trans
  clear hy
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (meet_sum_le (nsmul_nonneg (abs_nonneg _) _) (abs_nonneg _) (abs_nonneg _)).trans
      (add_nonpos ih hx)
end

/-- Pairs separated by price. -/
def Separate (f : B ⟶ A.F s) (g : C ⟶ A.F s) : Prop :=
  ∀ a b, T.val s (Trop.pair k (f a) ⊓ Trop.pair k (g b)) ≤ 0


lemma meet_add_price {x y z} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : T.val s (x ⊓ z) ≤ 0) (h' : T.val s (y ⊓ z) ≤ 0) :
    T.val s ((x+y) ⊓ z) ≤ 0 := by
  apply ((T.val s).mono (meet_sum_le hx hy hz)).trans
  rw [map_add]; exact add_nonpos h h'

lemma meet_base (f : B ⟶ A.F s) {y} (hy : 0 ≤ y)
    (h : ∀ a, T.val s (Trop.pair k (f a) ⊓ y) ≤ 0) (x) :
    T.val s (|Trop.map f.hom x| ⊓ y) ≤ 0 := by
  obtain ⟨n,u,hx⟩ := Trop.exists_abs_le_sum_pair x
  rw [← Trop.map_abs]
  apply le_trans ((T.val _).mono (inf_le_inf (Trop.map_mono f.hom hx) le_rfl))
  simp only [map_sum,Trop.map_pair]
  generalize (Finset.univ : Finset (Fin n)) = s'
  induction s' using Finset.induction_on with
  | empty => simp [hy]
  | insert _ _ ha ih =>
    rw [Finset.sum_insert ha]
    exact T.meet_add_price (Trop.pair_nonneg ..) (Finset.sum_nonneg (by
      intros;exact Trop.pair_nonneg ..)) hy (h _) ih


variable {T} {f : B ⟶ A.F s} {g : C ⟶ A.F s} {I : Type} {l : Filter I}

lemma Separate.terms (h : T.Separate f g) (x y) :
    T.val s (|Trop.map f.hom x| ⊓ |Trop.map g.hom y|) = 0 := by
  refine le_antisymm (T.meet_base f (abs_nonneg _) ?_ x)
    ((T.val s).nonneg (le_inf (abs_nonneg _) (abs_nonneg _)))
  intro a
  rw [inf_comm]
  exact T.meet_base g (Trop.pair_nonneg ..) (fun b => by rw [inf_comm];exact h a b) y

lemma Separate.relay (h : T.Separate f g) (x y) :
    |T.relay l f x| ⊓ |T.relay l g y| = 0 := by
  change |T.stamp s l _| ⊓ |T.stamp s l _| = _
  rw [← stamp_abs,← stamp_abs,← stamp_inf,T.stamp_zero]
  refine tendsto_const_nhds.congr (fun i => ?_)
  rw [Pi.inf_apply]
  change 0 = T.val s (abs (|Trop.map f.hom (x i)| ⊓ |Trop.map g.hom (y i)|))
  rw [abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _))]
  exact (h.terms _ _).symm

lemma Separate.meet (h : T.Separate f g) {x y : T.Space s l}
    (hx : T.Shield f x) (hy : T.Shield g y) : |x| ⊓ |y| ≤ 0 := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  exact (inf_le_inf (hx.trans (le_abs_self _)) (hy.trans (le_abs_self _))).trans
    (h.relay _ _).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices
