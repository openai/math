module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Recovery
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigid

/-! # Recovering algebraic maps from period tests -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix Filter
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {P Q S : Period ι}

lemma Carry.comp {d e : Matrix ι ι ℚ} (h : Q.Carry S d) (h' : P.Carry Q e) :
    P.Carry S (d * e) := by
  intro p _
  rw [mapQ_mul]
  intro x hx
  rw [← mulVec_mulVec]
  exact h p (h' p hx)

lemma std_carry (Z : Matrix ι ι ℤ) :
    (std ι).Carry (std ι) (Z.map (Int.castRingHom ℚ)) := by
  intro p _ x hx
  rw [fin_std,mem_lat_one] at hx ⊢
  intro i
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ =>
    (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (by simp; exact Padic.norm_int_le_one _)).trans (hx j))

lemma map_carry {dx dy : GL ι ℚ} (hx : (std ι).Match P dx)
    (hy : (std ι).Match Q dy) (Z : Matrix ι ι ℤ) :
    P.Carry Q (Rigid.rationalMap dx dy Z) :=
  (hy.carry.comp (std_carry Z)).comp hx.symm.carry

def PositiveTest (P Q : Period ι) (r δ : ℝ) : Prop :=
  ∀ u ∈ P.ml, ‖u.1‖ ≤ 2*r → ∃ v ∈ Q.ml, ‖u.1 - v.1‖ ≤ δ

variable {r δ : ℝ} {dx dy : GL ι ℚ}

lemma PositiveTest.near (h : P.PositiveTest Q r δ)
    (hx : (std ι).Match P dx) (hy : (std ι).Match Q dy) :
    NearLattice ((std ι).trans P dx) ((std ι).trans Q dy) (2*r) δ := by
  intro u hu
  have hm : (vec u, ()) ∈ (std ι).ml := mem_ml_std.mpr fun _ => ⟨_,rfl⟩
  obtain ⟨⟨v,_⟩,hv,hd⟩ := h _ (hx.ml.mpr hm) hu
  obtain ⟨x,rfl⟩ := (lin ((std ι).trans Q dy)).surjective v
  choose z hz using mem_ml_std.mp (hy.ml.mp hv)
  exact ⟨z, by rw [show vec z = x from funext hz]; exact hd⟩

lemma trans_real (P Q : Period ι) (dx dy : GL ι ℚ) (Z : Matrix ι ι ℤ) :
    P.transR Q (Rigid.rationalMap dx dy Z) =
      ((std ι).trans Q dy).val * Z.map (Int.castRingHom ℝ) * (((std ι).trans P dx)⁻¹).val := by
  have he : mapQ ℝ (Z.map (Int.castRingHom ℚ)) = Z.map (Int.castRingHom ℝ) := by ext; simp
  rw [transR,Rigid.rationalMap,mapQ_mul,mapQ_mul,he,mapQ_val,mapQ_val,map_inv]
  simp [trans,mul_assoc]


open MvPolynomial

local notation "N" => Fintype.card ι

lemma decode {κ : Type*} [Finite κ] (basis : κ → GL ι ℚ)
    (ps : Finset (MvPolynomial (ι × ι) ℚ)) :
    ∃ e : ℕ, ∀ {P Q : Period ι} {r δ T : ℝ}, 4*(N+1 : ℝ) ≤ T → T ≤ r → 0 < δ →
      T^e * δ ≤ 1 →
      ‖P.real.val‖ ≤ T → ‖(Q.real⁻¹).val‖ ≤ T →
      (∀ p ∈ ps, aeval (fun j => ((Q.real⁻¹).val * P.real.val) j.1 j.2) p = 0) →
      (∃ i, (std ι).Match P (basis i) ∧ ‖((std ι).trans P (basis i)).val‖ ≤ T) →
      (∃ i, (std ι).Match Q (basis i) ∧ ‖(((std ι).trans Q (basis i))⁻¹).val‖ ≤ T) →
      P.PositiveTest Q r δ →
      ∃ d : Matrix ι ι ℚ, P.Carry Q d ∧ ‖1 - P.transR Q d‖ ≤ 2*((N+1)*δ) / r ∧
        ∀ p ∈ ps, aeval (fun j => d j.1 j.2) p = 0 := by
  obtain ⟨e,he,hs⟩ := ((eventually_ge_atTop 2).and (eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_all.mpr fun p : ps =>
      Rigid.snap_matrix p.1 (basis i) (basis j))).exists
  refine ⟨e,?_⟩
  rintro P Q r δ T hT hr hδ hd ha hb hw ⟨i,hx,hx'⟩ ⟨j,hy,hy'⟩ h
  have ht : 2 ≤ T := by linarith [show (0:ℝ) ≤ N by positivity]
  have hr' : 0 < r := by linarith
  obtain ⟨Z,hZ⟩ := recover hr' hδ (hx'.trans hr) (by
      calc
        _ ≤ T * (3 * ((N+1)*δ)) := by gcongr
        _ = T * ((3 * (N+1))*δ) := by ring
        _ < T * (T*δ) := by
          gcongr
          linarith [show (0:ℝ) ≤ N by positivity]
        _ ≤ 1 := by
          rw [← mul_assoc,← sq]
          exact (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by linarith) he) hδ.le).trans hd) (h.near hx hy)
  rw [← trans_real] at hZ
  refine ⟨_,map_carry hx hy Z,hZ, fun p hp =>
    hs i j ⟨p,hp⟩ ht hδ.le hd ha hb (hZ.trans ?_) (hw p hp)⟩
  rw [div_le_iff₀ hr',← mul_assoc,mul_comm δ]
  exact mul_le_mul_of_nonneg_right (by linarith [show (0:ℝ) ≤ N by positivity]) hδ.le

end OAI.NumberTheory.Langlands.LatticeModifications.Period
