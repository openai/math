module
import OAI.NumberTheory.Langlands.LocalFieldModulus
public import OAI.NumberTheory.Langlands.Satake.Unramified
public import OAI.NumberTheory.Langlands.Satake.Cauchy.Series
public import OAI.NumberTheory.Langlands.MGL.IwasawaSum
import OAI.NumberTheory.Langlands.Satake.Delta
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.WhittakerScale
import OAI.NumberTheory.Langlands.MaxK
import OAI.NumberTheory.Langlands.ConductorBasic

/-!
# Restriction of spherical Whittaker functions to partitions

Gives the elementary recurrence of a Cauchy series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Satake

open Extensions
open MGL Finset _root_.OAI.NumberTheory.Langlands.Satake.Cauchy

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ψ : AddCharacter K} {A : Multiset ℂ} {W : MGL n K → ℂ}


private lemma ordBall_mem_zero (x : K) : x ∈ ordBall K 0 ↔ x ∈ integers K := by
  change x ∈ (ordBall K 0 : Set K) ↔ _
  rw [coe_ordBall_zero]
  rfl

lemma uvol_le_one_iff (x : Kˣ) : uvol x ≤ 1 ↔ (x : K) ∈ integers K := by
  simp [← ordBall_mem_zero, mem_ordBall_iff_modulus,uvol_eq_modulus]

lemma SphWh.dominant (h : SphWh ψ A W) (a : Fin n → Kˣ) (ha : W (diag a) ≠ 0) : ratios a = 1 := by
  apply le_antisymm _ (one_le_ratios _)
  refine (ratios_le_iff ..).mpr ⟨le_rfl,fun i j hij => ?_⟩
  rw [uvol_le_one_iff, ← ordBall_mem_zero]
  let y : K := (a i / a j : Kˣ)
  have hh := AddCharacter.forall_ordBall_mul (n:=0) h.nontriv y
  rw [h.conductor,neg_zero,sub_zero] at hh
  apply hh.mp
  intro x hx
  have ij : i < j := by omega
  have hr := h.eigen.right (diag a)
    ((root_mem_maxK ij.ne x).mpr ((ordBall_mem_zero _).mp hx))
  rw [diag_mul_root, h.wh.eq (root_mem_unip ij _)] at hr
  rw [simpleSum_root,ite_eq_left hij] at hr
  rw [mul_comm]
  apply Subtype.ext
  change (ψ (y*x) : ℂ) = 1
  exact mul_right_cancel₀ ha (hr.trans (one_mul _).symm)


private lemma triangle_eval {r : ℕ} (h : SphWh ψ A W) (a : Fin n → Kˣ) (ha : ratios a = 1)
    (p : Ech n K r) :
    W (diag a * triangular p) = W (diag (a * stepDiag K p.1.val)) := by
  have hψ : ψ (simpleSum (diag a * echU p * (diag a)⁻¹)) = 1 := by
    apply AddCharacter.eq_one_of_mem_ordBall
    rw [h.conductor,neg_zero,ordBall_mem_zero,simpleSum]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    split
    · rename_i hij
      rw [diag_conj_apply]
      apply mul_mem ((uvol_le_one_iff _).mp ((le_ratios a hij).trans_eq ha))
      exact (mem_maxK_iff.mp (echU_mem_maxK p)).1 i j
    · exact zero_mem _
  have hu := diag_conj_unip a (echU_mem_unip p)
  rw [show diag a * triangular p = _ * diag (a * stepDiag K p.1.val) from
       (show diag a * triangular p = diag a * echU p * (diag a)⁻¹ * _ by
         rw [map_mul,mul_assoc,inv_mul_cancel_left, mul_assoc];rfl), h.wh.eq hu,hψ]
  simp

def white (W : MGL n K → ℂ) (a : Fin n → Kˣ) : ℂ :=
  W (diag a) / ↑(Real.sqrt (borelDelta a))

omit [IsUltrametricDist K] in
lemma white_val (a : Fin n → Kˣ) :
    W (diag a) = √(borelDelta a) * white W a :=
  (mul_div_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.mpr (borelDelta_pos a)).ne')).symm


private lemma white_recur (h : SphWh ψ A W) (a : Fin n → Kˣ) (ha : ratios a = 1)
    (r : ℕ) (hr : r ≤ n) :
    ∑ J ∈ subsets n r, white W (a * stepDiag K J) = A.esymm r * white W a := by
  let F := fun x => W (diag a * x)
  have hf : RightK F := fun x _ hk => by
    dsimp [F]
    rw [← mul_assoc,h.eigen.right _ hk]
  have he : hecke r F = _ := h.eigen.hecke r hr (diag a)
  have hsqrt := Real.sqrt_pos.mpr (borelDelta_pos a)
  have hq := (one_lt_resCard K).trans' zero_lt_one
  let c : ℂ := (Real.sqrt (resCard K) : ℂ) ^ (r * (n-r)) * Real.sqrt (borelDelta a)
  apply mul_left_cancel₀ (show c ≠ 0 from mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (by positivity))) (Complex.ofReal_ne_zero.mpr hsqrt.ne'))
  trans hecke r F
  · rw [hf.hecke_eval r (fun J => W (diag (a * stepDiag K J))) (triangle_eval h _ ha), Finset.mul_sum]
    refine sum_congr rfl fun J hJ => ?_
    obtain rfl := (mem_subsets.mp hJ).symm
    have step := congrArg Complex.ofReal (sqrt_borelDelta_step (K:=K) J)
    push_cast at step
    rw [white_val (W:=W),nsmul_eq_mul, map_mul,Real.sqrt_mul (borelDelta_pos _).le]
    push_cast
    dsimp [c]
    rw [← step]
    ring
  · rw [he,white_val (W:=W),eigen]
    unfold c
    ring


lemma uvol_unifTuple (x : Vec n) (i : Fin n) :
    uvol (unifTuple K x i) = (resCard K : ℝ) ^ (-x i) := by
  have e : uvol (uniformizer K) = (resCard K : ℝ)⁻¹ := coe_modulus_uniformizer K
  rw [unifTuple,map_zpow,e,inv_zpow,zpow_neg]

lemma dominant_tuple (x : Vec n) :
    ratios (unifTuple K x) = 1 ↔ Antitone x := by
  have hq : (1:ℝ) < resCard K := by exact_mod_cast one_lt_resCard K
  constructor
  · intro h i j hij
    have := le_ratios_pow (unifTuple K x) hij
    rw [map_div,h,one_pow,div_le_one (uvol_pos _),uvol_unifTuple,uvol_unifTuple,
      zpow_le_zpow_iff_right₀ hq,neg_le_neg_iff] at this
    exact this
  · intro h
    refine le_antisymm ((ratios_le_iff ..).mpr ⟨le_rfl, fun i j hij => ?_⟩) (one_le_ratios _)
    rw [map_div,div_le_one (uvol_pos _),uvol_unifTuple,uvol_unifTuple,
      zpow_le_zpow_iff_right₀ hq,neg_le_neg_iff]
    exact h (by omega)


open Classical in
def whSeq (W : MGL n K → ℂ) (x : Vec n) : ℂ :=
  if 0 ≤ x then white W (unifTuple K x) else 0

lemma whSeq_zero : whSeq W 0 = W 1 := by
  simp [whSeq,show unifTuple K (0 : Vec n) = 1 by ext; simp [unifTuple],white]

lemma SphWh.series (h : SphWh ψ A W) : Series A (whSeq W) where
  card := h.eigen.card
  supp x hx := by
    rw [whSeq]
    split
    · rename_i h0
      have he : W (diag (unifTuple K x)) = 0 := by
        by_contra hn
        exact hx ⟨h0,(dominant_tuple x).mp (h.dominant _ hn)⟩
      rw [white,he,zero_div]
    · rfl
  recur x hx r hr := by
    rw [whSeq,up, ite_eq_left hx.1,
      ← white_recur h _ ((dominant_tuple _).mpr hx.2) _ hr]
    refine sum_congr rfl fun J _ => ?_
    have hx' : 0 ≤ x + inc J := fun i => add_nonneg (hx.1 i) (by unfold inc; split <;> norm_num)
    rw [whSeq,ite_eq_left hx']
    congr 1
    funext i
    simp only [unifTuple,inc,Pi.add_apply,zpow_add,Pi.mul_apply,stepDiag]
    split <;> simp


lemma HasEigen.uniformizer (h : HasEigen A W) (g : MGL n K) :
    W (g * scalar (Fin n) (Langlands.uniformizer K)) = A.prod * W g := by
  let F := fun x => W (g*x)
  have hf : RightK F := fun x _ hk => by dsimp [F]; rw [← mul_assoc,h.right _ hk]
  have he : Satake.hecke n F = _ := h.hecke n le_rfl g
  have ee : A.esymm n = A.prod := h.card ▸ A.esymm_card
  rw [hf.hecke_top] at he
  simpa only [eigen, tsub_self,mul_zero,pow_zero,one_mul,ee,F] using he

lemma HasEigen.prod_ne (h : HasEigen A W) (hw : W ≠ 0) : A.prod ≠ 0 := by
  intro e
  apply hw
  funext g
  simpa [e] using h.uniformizer (g * (scalar (Fin n) (Langlands.uniformizer K))⁻¹)

lemma white_scale (h : HasEigen A W) (x : Vec n) (t : ℕ) :
    white W (unifTuple K (fun i => x i + t)) = A.prod ^ t * white W (unifTuple K x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    let a : Fin n → Kˣ := fun _ => uniformizer K
    have ea : borelDelta a = 1 := by
      simp [a,borelDelta_apply,(uvol_pos _).ne']
    rw [pow_succ',mul_assoc, ← ih,
      show unifTuple K (fun i => x i + (t+1:ℕ)) = unifTuple K (fun i => x i + t) * a by
        funext i; simp [a,unifTuple,← add_assoc,zpow_add],
      white,white,map_mul,map_mul,ea,mul_one,
      show diag a = scalar (Fin n) (uniformizer K) by rfl,
      h.uniformizer,mul_div_assoc]

end OAI.NumberTheory.Langlands.Satake
