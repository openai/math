module

public import OAI.NumberTheory.RankCircuits.Prism
public import OAI.NumberTheory.RankCircuits.Over.Embeddings
public import OAI.NumberTheory.RankCircuits.W.Xi
public import OAI.NumberTheory.RankCircuits.WTag
import OAI.LinearAlgebra.TensorProduct.Induction

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A] {K : Type} [Field K] [NumberField K]

namespace WPrism

variable {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma ζ_u (j : Shift J) : ‖P.ζ j P.u‖ = Real.exp (-((p.val : ℝ)^j.val * P.μ)) :=
  P.teich.ghost_norm P.teich_norm _

lemma ζ_Xi (j : Shift J) : P.ζ j (P.Xi j) = 0 := by
  have hd : P.β (j,1) ∣ Over.ofL K (P.Xi j) :=
    (P.prod_beta j) ▸ Finset.dvd_prod_of_mem (fun σ => P.β (j,σ)) (Finset.mem_univ _)
  rwa [P.beta_dvd, PrismRaw.eval_ofL] at hd

private lemma Xi_head (j : Shift J) :
    ‖W.ghost j.val (W.head (-P.map (P.Xi j)))‖ = (p.val : ℝ)⁻¹ := by
  obtain ⟨a,b,ha,hb,e⟩ := P.Xi_eq j
  have h : (p.val : Ainf p) ∣ (-P.map (P.Xi j)) - (P.map P.u ^ P.e j * P.map b) := by
    rw [e,map_sub,map_mul,map_mul,map_pow,map_natCast]
    exact ⟨-P.map a, by ring⟩


  have hb' := (W.ghost_head_unit _ j.val).mp
    ((W.unit_ghost _ _).mp (hb.map P.map))
  rw [W.head_congr h, W.head_mul, (P.teich.power _).head,
    map_mul, map_pow, norm_mul, norm_pow, hb', mul_one, P.teich.ghost_norm P.teich_norm,
    ← Real.exp_nat_mul, mul_neg, mul_left_comm _ _ P.μ, P.e_mul,
    ← mul_assoc, zpow_neg, mul_inv_cancel₀ (W.qpow_pos _ _).ne', one_mul,
    Real.exp_neg, Real.exp_log (W.q_pos p)]

variable (A) in
@[expose] def wmap : P.R →+* W p A := (W.scalar A).comp P.map

lemma Xi_regular (j : Shift J) : IsRegular (P.wmap A (P.Xi j)) := by
  apply W.scalar_regular_head
  intro h
  have he : W.head (-P.map (P.Xi j)) = 0 := by
    rwa [W.head_eq_zero, dvd_neg, ← W.head_eq_zero]
  exact (inv_pos.mpr (W.q_pos p)).ne (by simpa [he] using P.Xi_head j)

lemma Xi_dvd (j : Shift J) (x : W p A) :
    P.wmap A (P.Xi j) ∣ x ↔ W.ghost j.val x = 0 := by
  rw [wmap,RingHom.comp_apply,← neg_dvd,← map_neg]
  refine W.generator _ _ ?_ (P.Xi_head j).ge _
  rw [map_neg, neg_eq_zero]
  exact P.ζ_Xi j

variable (A) in
@[expose] def overMap : P.T →+* Over K (W p A) := Over.map (P.wmap A)


@[expose] def color (v : FinEmb K p) (i : Node K J) : FinEmb K p :=
  PrismRaw.changeColor v i.2

lemma color_eval (i : Node K J) (x : P.T) :
    W.branchEval (color v i) i.1.val (P.overMap A x) =
      algebraMap (Cp p) A (P.eval i x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y =>
    simp only [overMap, Over.map_tmul, W.branchEval_tmul, PrismRaw.eval, Over.lift_tmul,
      wmap, RingHom.comp_apply, W.ghost_scalar, map_mul]
    rfl
  | _ => simp_all

lemma prod_overMap_beta (j : Shift J) :
    ∏ σ, P.overMap A (P.β (j,σ)) = Over.ofL K (P.wmap A (P.Xi j)) := by
  rw [← map_prod, P.prod_beta, overMap, Over.map_ofL]

lemma overMap_beta_regular (i : Node K J) :
    IsRegular (P.overMap A (P.β i)) := by
  obtain ⟨y,hy⟩ : P.overMap A (P.β i) ∣ Over.ofL K (P.wmap A (P.Xi i.1)) := by
    rw [← P.prod_overMap_beta]
    exact Finset.dvd_prod_of_mem (fun σ => P.overMap A (P.β (i.1,σ))) (Finset.mem_univ i.2)
  exact ((hy ▸ Over.regular_ofL K (P.Xi_regular _)) :
      IsRegular (P.overMap A (P.β i) * y)).of_mul_left


private lemma color_at (i : Node K J) (x : Over K (W p A)) :
    W.branchEval (color v i) i.1.val x =
      Over.atColor (W.ghost i.1.val) ((algebraMap (Cp p) A).comp v) i.2 x := by
  induction x using TensorProduct.inductionWithZero with
  | tmul x y => rw [W.branchEval_tmul, Over.atColor_tmul]; rfl
  | _ => simp_all

variable [IsGalois ℚ K]

lemma overMap_beta_dvd (i : Node K J) (x : Over K (W p A)) :
    P.overMap A (P.β i) ∣ x ↔ W.branchEval (color v i) i.1.val x = 0 := by
  rw [color_at]
  refine Over.dvd_of_color _ _ _ (P.Xi_regular _) (P.Xi_dvd _)
    _ (P.prod_overMap_beta i.1) ?_ _ _
  intro σ
  rw [← color_at (i.1,σ), P.color_eval, (P.beta_dvd ..).mp (dvd_refl _), map_zero]

lemma branch_eq (i : Node K J) :
    W.branch (color v i) i.1.val = Ideal.span {P.overMap A (P.β i)} := by
  ext
  rw [W.mem_branch, Ideal.mem_span_singleton, P.overMap_beta_dvd]

lemma mem_branch_pow (i : Node K J) (n : ℕ) (x : Over K (W p A)) :
    x ∈ W.branch (color v i) i.1.val ^ n ↔ P.overMap A (P.β i) ^ n ∣ x := by
  rw [P.branch_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]


/-- Cancel scalar not vanishing in branch. -/
lemma beta_cancel (i : Node K J) (t : P.T) (ht : P.eval i t ≠ 0)
    (n : ℕ) (x : Over K (W p A))
    (hx : P.overMap A (P.β i) ^ n ∣ P.overMap A t * x) :
    P.overMap A (P.β i) ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have h := (P.overMap_beta_dvd _ _).mp ((dvd_pow_self _ n.succ_ne_zero).trans hx)
    rw [map_mul, P.color_eval] at h
    obtain ⟨y,rfl⟩ := (P.overMap_beta_dvd i x).mpr
      (((isUnit_iff_ne_zero.mpr ht).map (algebraMap _ A)).mul_right_inj.mp (by rw [h,mul_zero]))
    rw [mul_left_comm, pow_succ'] at hx
    obtain ⟨a,ha⟩ := hx
    rw [mul_assoc] at ha
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih y ⟨a,(P.overMap_beta_regular i).left ha⟩)

/-- Coprimality over the fraction coefficient field shows up here by
a joint-tag test despite potentially badly colliding branch lattices. -/
lemma prod_overMap_beta_dvd (s : Finset (Node K J)) (m : Node K J → ℕ)
    (x : Over K (W p A)) :
    (∏ i ∈ s, P.overMap A (P.β i) ^ m i) ∣ x ↔
      ∀ i ∈ s, P.overMap A (P.β i) ^ m i ∣ x := by
  classical
  constructor
  · exact fun h _ hi => (Finset.dvd_prod_of_mem _ hi).trans h

  · induction s using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      intro h
      obtain ⟨y,rfl⟩ := h i (by simp)
      rw [Finset.prod_insert hi]
      apply mul_dvd_mul_left
      apply ih
      intro k hk
      apply P.beta_cancel k ((P.β i)^m i)
      · have hne : k ≠ i := by rintro rfl; contradiction
        rw [map_pow]
        exact pow_ne_zero _ (P.eval_beta_ne_zero hne)
      · rw [map_pow]
        exact h k (by simp [hk])

end WPrism
end OAI.NumberTheory.RankCircuits
