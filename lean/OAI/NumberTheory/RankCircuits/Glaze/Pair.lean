module
public import OAI.NumberTheory.RankCircuits.Glaze.Lantern
public import OAI.NumberTheory.RankCircuits.Analytic.Hartley

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze

open Real NumberField
variable {I : Type*}

/-- False is re+im; true is re−im. -/
def splitCoeff (s t : Bool) : ℂ →+ ℝ :=
  if s = t then Complex.reAddGroupHom
  else if s then -Complex.imAddGroupHom else Complex.imAddGroupHom

def splitMat (A : Matrix I I ℂ) : Matrix (I × Bool) (I × Bool) ℝ :=
  Matrix.of fun i j => splitCoeff i.2 j.2 (A i.1 j.1)

lemma split_mul (s t : Bool) (z w : ℂ) :
    splitCoeff s t (z*w) = ∑ u, splitCoeff s u z * splitCoeff u t w := by
  cases s <;> cases t <;> simp [splitCoeff] <;> ring

lemma split_le (s t : Bool) (z : ℂ) : ‖splitCoeff s t z‖ ≤ ‖z‖ := by
  unfold splitCoeff
  split
  · exact Complex.abs_re_le_norm _
  split
  · simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
  · exact Complex.abs_im_le_norm _

lemma Guard.splitMat [Finite I] {h} {A : Matrix I I ℂ} (a : Guard h A) :
    Guard (h+1) (splitMat A) := by
  cases nonempty_fintype I
  rw [Guard.iff]; rintro ⟨i,s⟩
  rw [Fintype.sum_prod_type]
  have w (t) (z : ℂ) : weight (splitCoeff s t z) ≤ weight z := by
    by_cases hz : z = 0
    · simp [hz]
    rw [weight]
    split
    · exact weight_nn _
    exact max_le (weight_ne hz) ((split_le ..).trans (norm_weight _))
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun t _ =>
    (Finset.sum_le_sum fun j _ => w t (A i j)).trans (Guard.iff.mp a i)).trans ?_
  simp only [Fintype.sum_bool, ← mul_two, exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le

lemma Lantern.splitMat [Finite I] {h δ ε} {S} {A : Matrix I I ℂ} (a : Lantern h δ ε S A) :
    Lantern (h+1) δ ε (fun i j => S i.1 j.1) (splitMat A) := by
  cases nonempty_fintype I
  obtain ⟨g,B,U,V,t,b,u,v,o,z,c,e⟩ := a
  refine ⟨g.splitMat, Glaze.splitMat B, Glaze.splitMat U, Glaze.splitMat V,t ×ˢ Finset.univ,
    b.splitMat,u.splitMat,v.splitMat, ?_, ?_, ?_, ?_⟩
  · intro i j bad; simp [Glaze.splitMat,o _ _ bad]
  · intro i j bad
    simp at bad
    simp [Glaze.splitMat,z _ _ bad]
  · rw [Finset.card_product, Nat.cast_mul, Nat.card_prod, Nat.cast_mul,← mul_assoc,
      Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact mul_le_mul_of_nonneg_right c (by positivity)
  intro i j
  have w := (split_le i.2 j.2 _).trans (e i.1 j.1)
  rw [tsum_fintype,map_sub,map_sub,map_sum] at w
  rw [tsum_fintype,Fintype.sum_prod_type]
  simpa only [split_mul] using! w

variable {K : Type*} [Field K]

/-- Real actor on embedding axes, in Hartley coordinates. -/
def render (A : Matrix I I K) : Matrix (I × Arch K) (I × Arch K) ℝ :=
  open Classical in Matrix.of fun i j =>
    (if j.2 = i.2 then (i.2 (A i.1 j.1)).re else 0) +
    (if j.2 = star i.2 then (i.2 (A i.1 j.1)).im else 0)

lemma render_hart [NumberField K] [Fintype I] (A : Matrix I I K) (x : I → K)
    (i : I) (g : Arch K) :
    (render A).mulVec (fun j => hart j.2 (x j.1)) (i,g) = hart g (A.mulVec x i) := by
  classical
  simp only [render,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.of_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show hart g (A i j * x j) =
    (g (A i j)).re * hart g (x j) + (g (A i j)).im * hart (star g) (x j) from by
      rw [hart_star,hart_def,hart_def,map_mul,Complex.mul_re,Complex.mul_im]; ring]
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

open NumberField.InfinitePlace

def side (v : InfinitePlace K) : Bool → Arch K
  | false => v.embedding
  | true => star v.embedding

lemma mk_side (v : InfinitePlace K) (b) : InfinitePlace.mk (side v b) = v := by
  cases b
  · exact mk_embedding v
  exact (mk_conjugate_eq _).trans (mk_embedding v)

variable [IsTotallyComplex K]

lemma star_ne (g : Arch K) : star g ≠ g :=
  fun e => IsTotallyComplex.complexEmbedding_not_isReal g (ComplexEmbedding.isReal_iff.mpr e)

def hueChart : InfinitePlace K × (I × Bool) ≃ I × Arch K :=
  Equiv.ofBijective (fun x => (x.2.1, side x.1 x.2.2)) (by
    constructor
    · rintro ⟨v,i,b⟩ ⟨w,j,c⟩ e
      dsimp at e
      obtain ⟨rfl,eq⟩ := Prod.mk.inj e
      have ev : v = w := by rw [←mk_side v b,eq,mk_side]
      subst w
      cases b <;> cases c
      · rfl
      · exact (star_ne _ eq.symm).elim
      · exact (star_ne _ eq).elim
      · rfl
    · rintro ⟨i,g⟩
      rcases mk_eq_iff.mp (mk_embedding (InfinitePlace.mk g)) with h|h
      · exact ⟨(_,i,false),Prod.ext rfl h⟩
      · exact ⟨(_,i,true),Prod.ext rfl h⟩)

lemma lantern_render [NumberField K] [Finite I] {A : Matrix I I K} {h δ ε : ℝ}
    {P : InfinitePlace K × I → InfinitePlace K × I → Prop}
    (H : ∀ v, Lantern h δ ε (fun i j => P (v,i) (v,j)) (A.map v.embedding)) :
    Lantern (h+1) δ ε
      (fun i j => P (InfinitePlace.mk i.2,i.1) (InfinitePlace.mk j.2,j.1)) (render A) := by
  have e : render A = tile hueChart (fun v => splitMat (A.map v.embedding)) := by
    apply tile_of
    · intro v w i j h
      change render A (i.1,side v i.2) (j.1,side w j.2) = 0
      have n : side w j.2 ≠ side v i.2 := fun he => h (by rw [←mk_side v i.2,←he,mk_side])
      have m : side w j.2 ≠ star (side v i.2) := fun he => h (by
        rw [←mk_side w j.2,he]
        exact ((mk_conjugate_eq _).trans (mk_side _ _)).symm)
      simp [render,n,m]
    · rintro v ⟨i,b⟩ ⟨j,c⟩
      change render A (i,side v b) (j,side v c) = _
      cases b <;> cases c <;>
        simp [render,splitMat,splitCoeff,side,star_ne, Ne.symm (star_ne v.embedding)]
  rw [e]
  refine lantern_tile hueChart (fun v => (H v).splitMat.widen fun i j p => ?_)
  change P (InfinitePlace.mk (side v i.2),_) (InfinitePlace.mk (side v j.2),_)
  rwa [mk_side,mk_side]

end OAI.NumberTheory.RankCircuits.Glaze
