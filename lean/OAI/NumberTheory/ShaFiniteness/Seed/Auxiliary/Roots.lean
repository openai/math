module
public import OAI.NumberTheory.ShaFiniteness.Seed.Auxiliary.Blocks

/-!
# Template zeros from blocks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


lemma sum_grid (k : ℕ) [NeZero k] : ∑ t : Grid k, t.val = 0 := by
  let f := (grid k).subtype.comp Grid.pair
  rw [← Equiv.sum_comp Grid.ofPair.toEquiv]
  change (∑ x, f x) = 0
  rw [← map_sum, Fintype.sum_prod_type]
  have : (∑ i : ZMod k, ∑ j : ZMod k, (i,j)) = 0 := by
    ext
    · simp [Prod.fst_sum,ZMod.card, nsmul_eq_mul]
    · simp [Prod.snd_sum,ZMod.card, nsmul_eq_mul]
  rw [this,map_zero]

namespace Seed.Aux.Blocks

variable {E : Geo} {T : Twist E} {q : Nat.Primes} {e : Pad q} {m : ℕ} (B : Blocks T m e)

def N := Fintype.card B.ι

def depth := B.N + 4

def radius := rad q ^ B.depth

lemma radius_pos : 0 < B.radius := pow_pos (rad_pos q) _

lemma radius_lt : B.radius < 1 := pow_lt_one₀ (rad_pos q).le (rad_lt q) (by unfold depth; omega)

abbrev level := twoOrThree q ^ B.d

instance (i : B.ι) : NeZero (B.k i) :=
  ⟨ne_zero_of_dvd_ne_zero
    (pow_pos (lt_of_lt_of_le (by decide) (two_le_twoOrThree q)) B.d).ne' (B.dvd i)⟩

lemma unit (i : B.ι) : (World.fin e).v (B.k i : ℂ) = 1 :=
  (World.v_nat_unit ..).mpr fun h =>
    (World.v_nat_unit ..).mp (twoOrThree_unit e B.d) (dvd_trans h (B.dvd i))

abbrev Index := Σ i, Grid (B.k i)

instance : Nonempty B.Index := ⟨⟨B.i₀, 0⟩⟩

lemma card : Fintype.card B.Index = m ^ 2 := by
  simp [Index, Fintype.card_sigma, Grid.card, B.total]

def root (x : B.Index) : Pt := B.C x.1 + x.2.val

lemma sum_root : ∑ x, B.root x = 0 := by
  rw [Fintype.sum_sigma]
  simp [root, Finset.sum_add_distrib, sum_grid, Grid.card, B.sum]

lemma level_root (x) : B.level • B.root x = B.level • B.C x.1 := by
  rw [root,smul_add,mem_grid.mp (grid_mono (B.dvd x.1) x.2.property),add_zero]

lemma sep_root : Pairwise fun x y => B.radius < E.rho (.fin e) (B.root x - B.root y) := by
  intro x y h
  by_cases he : x.1 = y.1
  · obtain ⟨i,s⟩ := x; obtain ⟨j,t⟩ := y
    obtain rfl : i = j := he
    have ne : s.val ≠ t.val := by rintro e; have := Subtype.ext e; subst s; contradiction
    simp only [root, add_sub_add_left_eq_sub,
      E.rho_grid_unit _ (B.unit i) ((grid _).sub_mem s.property t.property) (sub_ne_zero.mpr ne)]
    exact B.radius_lt
  · apply lt_of_lt_of_le _ (E.rho_nsmul_le _ B.level _)
    rw [smul_sub,level_root,level_root,← smul_sub]
    exact B.sep he

lemma inj_root : Function.Injective B.root := by
  intro x y h
  by_contra ne
  have : 0 < E.rho (.fin e) (B.root x - B.root y) := B.radius_pos.trans (B.sep_root ne)
  simp [h] at this

lemma root_padAlg (x) : B.root x ∈ Defined E (padAlg e) :=
  (Twist.defined_iff (T.defined_zero_alg.mono (alg_le_padAlg e))).mp
    (((B.defined x.1).mono (padQ_le e)).add
      (Defined.mono (alg_le_padAlg e) (grid_algebraic E _ x.2.property)))

lemma twist_root {g : AutC} (hg : Fixes g (padQ e)) (x) :
    ∃ y, B.root y = T.twist g (B.root x) := by
  rw [root, Twist.twist_add, B.defined x.1 g hg]
  exact ⟨⟨x.1,⟨E.auto g x.2.val,by simp [mem_grid,← map_nsmul,x.2.val_killed]⟩⟩,rfl⟩

lemma fixed_root {g : AutC} (hg : Fixes g (padQ e))
    (h : ∀ X ∈ grid B.level, E.auto g X = X) (x) :
    T.twist g (B.root x) = B.root x := by
  rw [root, Twist.twist_add, B.defined x.1 g hg, h _ (grid_mono (B.dvd x.1) x.2.property)]

lemma offset : ∃ Y ∈ Defined E (padQ e), E.rho (.fin e) Y = B.radius :=
  exists_depth E e B.depth (by unfold depth; omega)

lemma avoid : ∃ P, T.Defined (padQ e) P ∧ ∀ x, B.root x ≠ P := by
  obtain ⟨Y,hy,h⟩ := B.offset
  let x : B.Index := ⟨B.i₀,0⟩
  have hx : T.Defined (padQ e) (B.root x) := by simpa [x,root] using B.defined B.i₀
  refine ⟨_,hx.add hy,fun y he => ?_⟩
  have hr : E.rho (.fin e) (B.root y - B.root x) = B.radius := by rw [he,add_sub_cancel_left,h]
  rcases eq_or_ne y x with rfl | ne
  · simpa using B.radius_pos.trans_eq hr.symm
  · exact (B.sep_root ne).ne' hr

lemma probe {x P} (h : E.rho (.fin e) (P - B.root x) = B.radius) (i) :
    B.radius ≤ E.rho (.fin e) (B.k i • (P - B.C i)) := by
  rcases eq_or_ne i x.1 with rfl|ne
  · rw [show P - B.C x.1 = P - B.root x + x.2.val by rw [root]; abel,
      smul_add,x.2.val_killed,add_zero,E.rho_unit _ (h.trans_lt B.radius_lt) (B.unit _),h]
  · obtain ⟨n,hn⟩ := B.dvd i
    apply le_trans _ (E.rho_nsmul_le _ n _)
    rw [← mul_smul,mul_comm n,← hn,smul_sub]
    have hi : B.radius < dst E e (B.level • B.root x) (B.level • B.C i) := by
      rw [dst,level_root,← smul_sub]
      exact B.sep ne.symm
    have hp : dst E e (B.level • P) (B.level • B.root x) ≤ B.radius := by
      rw [dst,← smul_sub,← h]
      exact E.rho_nsmul_le ..
    exact hi.le.trans_eq (dst_far (hp.trans_lt hi)).symm

end Seed.Aux.Blocks

end OAI.NumberTheory.ShaFiniteness
