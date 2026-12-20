module
public import OAI.NumberTheory.RankCircuits.Glaze.Pair
public import OAI.NumberTheory.RankCircuits.Glaze.Trim
public import OAI.NumberTheory.RankCircuits.Rectangle.Lanes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze


open Square NumberField Module Real

variable {K L : Type} [Field K] [NumberField K] (k : Kit K)

def forth : Matrix (L × Arch K) (L × Arch K) ℝ :=
  tile (Equiv.refl _) (fun _ => k.fwd)
def back : Matrix (L × Arch K) (L × Arch K) ℝ :=
  tile (Equiv.refl _) (fun _ => k.inv)

lemma forth_off (i j : L × Arch K) (h : i.1 ≠ j.1) :
    forth k i j = 0 := by simp [forth,tile,h]

lemma arch_volume (K : Type) [Field K] [NumberField K] :
    (Nat.card (Arch K) : ℝ) ≤ exp (log (finrank ℚ K)) := by
  rw [exp_log (deg_cast_pos K)]
  simp [Nat.card_eq_fintype_card,Arch,Embeddings.card]

lemma guard_forth [Finite L] :
    Guard (k.cost + log (finrank ℚ K)) (forth (L := L) k) :=
  guard_tile _ fun _ => Guard.dense k.forward k.nonneg (arch_volume K)

lemma guard_back [Finite L] :
    Guard (k.cost + log (finrank ℚ K)) (back (L := L) k) :=
  guard_tile _ fun _ => Guard.dense k.back k.nonneg (arch_volume K)

variable [Fintype L]
lemma forth_back [DecidableEq (L × Arch K)] :
    forth (L := L) k * back k = 1 := by
  classical
  rw [forth,back,tile_mul]
  simp_rw [k.mul_inv]
  exact (tile_one _).symm

lemma back_forth [DecidableEq (L × Arch K)] :
    back (L := L) k * forth k = 1 :=
  mul_eq_one_comm.mp (forth_back k)

/-- On any integer vector in lane coordinates. -/
lemma forth_vec (x : L → 𝓞 K) :
    (forth k).mulVec (fun j => k.coord L x j) = fun i => hart i.2 (x i.1 : K) := by
  classical
  funext ⟨i,g⟩
  change (∑ j, _) = _
  rw [Fintype.sum_prod_type,Finset.sum_eq_single i _ (by simp)]
  · simp only [forth,tile,Equiv.refl_symm,Equiv.refl_apply, Matrix.of_apply, ↓reduceIte]
    exact congrFun (k.fwd_mulVec (x i)) g
  · intro j _ h
    exact Finset.sum_eq_zero fun y _ => mul_eq_zero_of_left (forth_off k (i,g) (j,y) h.symm) _

private lemma thru_columns {I : Type} [Fintype I] (A B : Matrix I I ℝ)
    (h : ∀ x : I → ℤ, A.mulVec (fun j => x j) = B.mulVec (fun j => x j)) : A = B := by
  classical
  ext i j
  simpa [Matrix.mulVec,dotProduct] using congrFun (h (fun t => if t=j then 1 else 0)) i

include k in
private lemma thru_basis (X Y : Matrix (L × Arch K) (L × Arch K) ℝ)
    (h : ∀ x : L → 𝓞 K, X.mulVec (fun i => hart i.2 (x i.1 : K)) = Y.mulVec (fun i => hart i.2 (x i.1 : K))) :
    X = Y := by
  classical
  have g : X * forth k = Y * forth k := by
    refine thru_columns _ _ fun x => ?_
    obtain ⟨x,rfl⟩ := (k.coord L).surjective x
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,forth_vec]
    exact h x
  have a := congrArg (· * (back (L := L) k)) g
  rwa [Matrix.mul_assoc,Matrix.mul_assoc,forth_back,Matrix.mul_one,Matrix.mul_one] at a

lemma render_vec (A : Matrix L L K) (x : L → K) :
    (render A).mulVec (fun i => hart i.2 (x i.1 : K)) = fun i => hart i.2 (A.mulVec x i.1) :=
  funext fun _ => render_hart _ _ _ _

include k in
lemma render_mul (A B : Matrix L L K) : render (A*B) = render A * render B := by
  apply thru_basis k
  intro x
  let y : L → K := fun i => x i
  rw [←Matrix.mulVec_mulVec, render_vec _ y, render_vec _ y, render_vec, Matrix.mulVec_mulVec]

/-- Integral ruler action from real conjugation. -/
lemma ruler_back (A : Matrix L L K) (h : Integral A) :
    ∃ M, pushZ M = back k * render A * forth k ∧
      ∀ x, M.mulVec (k.coord L x) = k.coord L (Track.act A x) := by
  classical
  let B := back k * render A * forth k
  have e (x) : B.mulVec (fun i => k.coord L x i) = fun i => (k.coord L (Track.act A x) i : ℝ) := by
    unfold B
    rw [←Matrix.mulVec_mulVec, forth_vec, ←Matrix.mulVec_mulVec,
      render_vec A (fun i => (x i : K)), ←Track.coe_act h x, ←forth_vec k (Track.act A x),
      Matrix.mulVec_mulVec,back_forth,Matrix.one_mulVec]
  have whole i j : ∃ m : ℤ, (m : ℝ) = B i j := by
    obtain ⟨x,v⟩ := (k.coord L).surjective (fun t => if t=j then 1 else 0)
    exact ⟨_, by simpa [v,Matrix.mulVec,dotProduct] using (congrFun (e x) i).symm⟩
  choose m hm using whole
  have g : pushZ (Matrix.of m) = B := Matrix.ext hm
  refine ⟨_,g,fun x => ?_⟩
  have w := pushZ_mulVec (Matrix.of m) (k.coord L x)
  rw [g,e] at w
  funext i
  exact_mod_cast congrFun w.symm i

omit [Fintype L] in
lemma render_scalar [Finite L] [DecidableEq L] [IsTotallyComplex K] (a : K) :
    Guard (house a + log (finrank ℚ K)) (render (a • (1 : Matrix L L K))) := by
  let B := render (a • (1 : Matrix L L K))
  let D (l : L) : Matrix (Arch K) (Arch K) ℝ := Matrix.of fun i j => B (l,i) (l,j)
  have v : B = tile (Equiv.refl _) D := by
    apply tile_of
    · intro x y i j h; simp [B,render,h]
    · exact fun _ _ _ => rfl
  change Guard _ B
  rw [v]
  refine guard_tile _ fun l => Guard.dense (fun i j => ?_) (house_nonneg _) (arch_volume K)
  simp [D,B,render]
  split
  · subst j
    rw [ite_eq_right (star_ne i).symm, add_zero]
    exact (Complex.abs_re_le_norm _).trans (le_house ..)
  rw [zero_add]; split
  · exact (Complex.abs_im_le_norm _).trans (le_house ..)
  rw [abs_zero]; positivity

end OAI.NumberTheory.RankCircuits.Glaze
