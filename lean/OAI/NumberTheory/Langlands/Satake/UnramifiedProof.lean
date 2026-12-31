module
public import OAI.NumberTheory.Langlands.Satake.Unramified
import OAI.NumberTheory.Langlands.Satake.WhBounds
import OAI.NumberTheory.Langlands.Satake.Cauchy.Pad
import OAI.NumberTheory.Langlands.MGL.BinaryK
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
import OAI.NumberTheory.Langlands.MaxK

/-!
# The spherical integral

Apply the Cauchy identities to spherical Whittaker values, using
spherical Iwasawa integration.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Satake

open Extensions
open MGL RS _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.Satake.Cauchy

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} {A B : Multiset ℂ} {W W' : MGL n K → ℂ}
    {V : MGL (n+1) K → ℂ}

private def cutoff : (Fin n → K) → ℂ :=
  {x | ∀ i, x i ∈ integers K}.indicator (fun _ => 1)


omit [LocalFld K] in
private lemma cutoff_mul (g : MGL n K) (k : maxK n K) :
    cutoff (lastRow (g * k.val)) = cutoff (lastRow g) := by
  classical
  simp only [lastRow_mul,cutoff,Set.indicator,Set.mem_ofPred_eq,mem_integers,
    ← pi_norm_le_iff_of_nonneg zero_le_one, ← rowSize_eq_norm, mem_maxK.mp k.prop]

private lemma nu_tuple (x : Vec n) (s : ℂ) :
    nu s (diag (unifTuple K x)) = ((resCard K : ℂ) ^ (-s)) ^ wt x := by
  have hq := (one_lt_resCard K).trans' zero_lt_one
  rw [nu_apply]
  change (↑(uvol (det (diag (unifTuple K x)))) : ℂ) ^ s = _
  rw [det_diag,map_prod]
  simp only [uvol_unifTuple]
  have e (l : Finset (Fin n)) : (∏ i ∈ l, (resCard K : ℝ) ^ (-x i)) = (resCard K : ℝ) ^ (∑ i ∈ l, -x i) := by
    induction l using Finset.induction with
    | empty => simp
    | @insert i l hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,zpow_add₀ (by positivity),ih]
  rw [e,Finset.sum_neg_distrib]
  rw [← Complex.cpow_int_mul, Complex.cpow_def_of_ne_zero, Complex.cpow_def_of_ne_zero]
  · rw [← Complex.ofReal_log (by positivity),Real.log_zpow, Complex.ofReal_mul,
      Complex.ofReal_log (by positivity)]
    unfold wt
    push_cast
    ring_nf
  · exact_mod_cast hq.ne'
  · exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma cutoff_diag (x : Vec (n+1)) :
    cutoff (lastRow (diag (unifTuple K x))) = if 0 ≤ x (Fin.last n) then 1 else 0 := by
  classical
  simp only [cutoff,Set.indicator,Set.mem_ofPred_eq,lastRow_apply,val_diag,Matrix.diagonal_apply]
  have hq : (1:ℝ) < resCard K := by exact_mod_cast one_lt_resCard K
  simp [apply_ite (· ∈ integers K),← uvol_le_one_iff, uvol_unifTuple,
        zpow_le_one_iff_right₀ hq, -zpow_neg]


private lemma equal_diag (hn : 0 < n) (h : SphWh ψ A W) (x : Vec n) (s : ℂ) :
    (borelDelta (unifTuple K x))⁻¹ • ieqFn W W' cutoff s (diag (unifTuple K x)) =
      whSeq W x * whSeq W' x * ((resCard K : ℂ) ^ (-s)) ^ wt x := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ieqFn,nu_tuple,cutoff_diag,whSeq,whSeq]
    by_cases hx : 0 ≤ x
    · rw [ite_eq_left hx,ite_eq_left hx,ite_eq_left (show 0 ≤ x (Fin.last n) from hx _),mul_one,white,white,div_mul_div_comm, ← sq,
        ← Complex.ofReal_pow,Real.sq_sqrt (borelDelta_pos _).le,
        Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul,← mul_assoc]
    rw [ite_eq_right hx,zero_mul,zero_mul]
    split
    · rename_i he
      have : W (diag (unifTuple K x)) = 0 := by
        by_contra ha
        have hd := (dominant_tuple _).mp (h.dominant _ ha)
        exact hx fun i => he.trans (hd (Fin.le_last _))
      simp [this]
    · simp

omit [LocalFld K] [IsUltrametricDist K] in
private lemma diag_snoc (a : Fin n → Kˣ) :
    embedUL (Nat.le_succ n) (diag a) = diag (Fin.snoc a 1) := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [embedUL_apply,Matrix.diagonal_apply, Matrix.one_apply]


omit [IsUltrametricDist K] in
private lemma adj_aux (a : Fin n → Kˣ) (s : ℂ) :
    (borelDelta a)⁻¹ • iadjFn V W' s (diag a) =
      white V (Fin.snoc a 1) * white W' a * nu s (diag a) := by
  let d := ∏ i, uvol (a i)
  have hd : 0 < d := Finset.prod_pos fun _ _ => uvol_pos _
  have hδ := borelDelta_pos a
  have hs : nu s (diag a) = nu (s - 1/2) (diag a) * ↑(Real.sqrt d) := by
    have e : nu (1/2) (diag a) = ↑(Real.sqrt d) := by
      have : detNorm (diag a) = d := by
        change uvol (det (diag a)) = d
        rw [det_diag,map_prod]
      rw [nu_apply,this,Real.sqrt_eq_rpow,Complex.ofReal_cpow hd.le]
      push_cast
      rfl
    rw [← e,← nu_add,sub_add_cancel]
  have he : borelDelta (Fin.snoc a 1) = borelDelta a * d := by simp [borelDelta_snoc,d]
  rw [iadjFn,diag_snoc,white,white,he,hs,Real.sqrt_mul hδ.le,Complex.real_smul,
    div_mul_div_comm,← Complex.ofReal_mul,mul_right_comm √(borelDelta a),← sq,Real.sq_sqrt hδ.le]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hd).ne']


private lemma adj_diag (h : SphWh ψ A V) (x : Vec n) (s : ℂ) :
    (borelDelta (unifTuple K x))⁻¹ • iadjFn V W' s (diag (unifTuple K x)) =
      whSeq V (Fin.snoc x 0) * whSeq W' x * ((resCard K : ℂ) ^ (-s)) ^ wt x := by
  let y : Vec (n+1) := Fin.snoc x 0
  have eq : Fin.snoc (unifTuple K x) (1:Kˣ) = unifTuple K y := by
    funext i; cases i using Fin.lastCases <;> simp [unifTuple,y]
  rw [adj_aux,nu_tuple,whSeq,whSeq,eq]
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := by
      intro i; cases i using Fin.lastCases
      · simp [y]
      · simpa [y] using hx _
    rw [ite_eq_left hx,ite_eq_left hy]
  · have : V (diag (unifTuple K y)) = 0 := by
      by_contra ha
      have hd := (dominant_tuple _).mp (h.dominant _ ha)
      exact hx fun i => by simpa [y] using hd (Fin.le_last (Fin.castSucc i))
    rw [ite_eq_right hx, mul_zero,white,this,zero_div,zero_mul]


omit [IsUltrametricDist K] in
private lemma nu_unip_sat (u : unip n K) (s : ℂ) : nu s u.val = 1 := by
  change (↑(uvol (det u.val)) : ℂ) ^ s = 1
  simp [det_of_mem_unip u.prop]

public theorem proveUnramified : Unramified where
  est h := h.est_proof
  integral {n} hn {K} _ _ _ _ _ b {ψ A B W W'} h h' hv {Φ} hΦ {s} hs := by
    have hq := one_lt_resCard K
    have hp := hq.trans' zero_lt_one
    rw [MerUnits.ofRoots_apply hq]
    let z := (resCard K : ℂ)^(-s)
    have hz : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hp.ne'))
    have hsmall : Cauchy.Small A B z := by
      intro a ha b hb
      have := hs _ (Multiset.mem_tensor.mpr ⟨_,ha,_,hb,rfl⟩)
      dsimp [z]
      rw [norm_mul,Complex.norm_natCast_cpow_of_pos hp, Complex.neg_re,Real.rpow_neg (by positivity),
        ← div_eq_mul_inv,div_lt_one (by positivity)]
      exact this
    cases b with
    | equal =>
      have : Φ = cutoff := hΦ rfl
      subst Φ
      refine qHaar_spherical _ hv ?_ ?_ ?_
      · intro u g
        simp only [bFn,ieqFn]
        rw [h.wh.mul_inv h'.wh, lastRow_mul_of_mem_unip u.prop,map_mul,nu_unip_sat,one_mul]
      · intro g k
        simp only [bFn,ieqFn]
        rw [h.eigen.right _ k.prop,h'.eigen.right _ k.prop, cutoff_mul,map_mul,
          nu_of_mem_maxK k.prop,mul_one]

      · simp only [bFn,equal_diag hn h]
        have he := Cauchy.cauchy h.series h'.series hz hsmall
        rw [whSeq_zero,whSeq_zero,div_eq_mul_inv] at he
        exact he
    | adj =>
      refine qHaar_spherical _ hv ?_ ?_ ?_
      · intro u g
        have hw : ψ.IsWhittaker (fun g => W (embedUL (Nat.le_succ n) g)) := by
          intro u g
          dsimp only
          rw [map_mul,h.wh.eq ((embedUL_mem_unip ..).mpr u.prop),simpleSum_embedUL]
          rfl
        simp only [bFn,iadjFn]
        rw [hw.mul_inv h'.wh,map_mul,nu_unip_sat,one_mul]
      · intro g k
        simp only [bFn,iadjFn,map_mul]
        rw [h.eigen.right _ ((embedUL_mem_maxK ..).mpr k.prop),h'.eigen.right _ k.prop,
          nu_of_mem_maxK k.prop,mul_one]
      · simp only [bFn,adj_diag h]
        have he := cauchy_adj h.series h'.series hz hsmall
        rw [whSeq_zero,whSeq_zero,div_eq_mul_inv] at he
        exact he

end OAI.NumberTheory.Langlands.Satake
