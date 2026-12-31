module

public import OAI.NumberTheory.Langlands.LatticeModifications.Galaxy.Disc

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Galaxy
variable {C : Ac} [Tensor C] {M E : WireSys C} (G : Galaxy M E)
  {X : C}

lemma rdist_map (f : M.Emb E) (x y : M.pred X) :
    rdist (f x) (f y) = rdist x y := by
  rw [rdist, f.gap_app, f.gap_app]
  rfl

lemma rdist_hull (x y : E.pred X) :
    rdist (G.hull x) (G.hull y) ≤ G.n * rdist x y := by
  have bound (s : Finset (Fin G.n)) :
      rdist (s.sup fun g => G.twirl g x) (s.sup fun g => G.twirl g y) ≤
        s.card * rdist x y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.sup_insert,Finset.sup_insert, Finset.card_insert_of_notMem h]
      refine le_trans ((le_add_of_nonneg_right (rdist_nonneg _ _)).trans
        (rdist_sup_add_rdist_inf _ _ _ _)) ?_
      rw [rdist_map,Nat.cast_add,Nat.cast_one,add_comm _ 1,add_mul,one_mul]
      exact add_le_add le_rfl ih
  rw [← rdist_map G.inc,G.inc_hull,G.inc_hull]
  simpa using bound Finset.univ

def tax (x : E.pred X) : ℝ :=
  rk (G.hull x) - rk x

lemma rdist_tax (x : E.pred X) :
    rdist x (G.inc (G.hull x)) = G.tax x := by
  rw [rdist_of_le (G.contained _),G.inc.rk_app]
  rfl

lemma tax_nonneg (x : E.pred X) : 0 ≤ G.tax x := by
  rw [← G.rdist_tax]
  exact rdist_nonneg _ _

lemma abs_tax_sub (x y : E.pred X) :
    |G.tax x - G.tax y| ≤ (G.n + 1) * rdist x y := by
  rw [tax,tax,sub_sub_sub_comm,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add ((abs_rk_sub_le_rdist _ _).trans
    (G.rdist_hull x y)) (abs_rk_sub_le_rdist x y))

lemma tax_le (x : E.pred X) (y : M.pred X) :
    G.tax x ≤ (G.n + 1) * rdist x (G.inc y) := by
  have h : G.tax (G.inc y) = 0 := by
    rw [tax,G.hull_inc,G.inc.rk_app,sub_self]
  simpa only [h,sub_zero,abs_of_nonneg (G.tax_nonneg x)] using G.abs_tax_sub x (G.inc y)

end Galaxy

end OAI.NumberTheory.Langlands.LatticeModifications
