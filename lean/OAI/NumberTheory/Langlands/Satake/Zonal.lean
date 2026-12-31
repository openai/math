module

public import OAI.NumberTheory.Langlands.SatakeLaw
public import OAI.NumberTheory.Langlands.Satake.Sum
import OAI.NumberTheory.Langlands.VietaExistence
public import OAI.NumberTheory.Langlands.Newton

/-!
# Normalized spherical coefficients and existence of the Satake multiset
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.Satake

open Extensions

open MGL (maxK)

/-- Inputs: central character and spherical line. -/
structure HilbBase (n : ℕ) (K : Type) [NontriviallyNormedField K] : Prop where
  central (π : HilbDual (MGL n K)) (z : Kˣ) (v : π.rep) :
    π.rep.ρ (MGL.scalar (Fin n) z) v = (π.central z : ℂ) • v
  line (π : HilbDual (MGL n K)) {v w : π.rep} (hv : v ∈ π.rep.fixed (maxK n K))
    (hne : v ≠ 0) (hw : w ∈ π.rep.fixed (maxK n K)) : ∃ c : ℂ, w = c • v

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]

/-- Normalized spherical coefficient. -/
structure Zonal (π : HilbDual (MGL n K)) (f : MGL n K → ℂ) : Prop where
  diagonal : f ∈ π.diagonal
  right : RightK f
  one : f 1 = 1

variable {π : HilbDual (MGL n K)} {f : MGL n K → ℂ}

private lemma right_orbit {v : π.rep} (hv : v ∈ π.rep.fixed (maxK n K)) :
    RightK (fun g => π.rep.ρ g v) := by
  intro g k hk
  dsimp only
  rw [map_mul, mul_apply_eq_comp, hv k hk]

lemma exists_zonal (h : π.Spherical) : ∃ f, Zonal π f := by
  obtain ⟨w,hw,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  let v := (‖w‖:ℂ)⁻¹ • w
  have hv := Submodule.smul_mem _ (‖w‖:ℂ)⁻¹ hw
  have h1 : ‖v‖ = 1 := by simp [v, norm_smul, hne]
  refine ⟨fun g => ⟪v, π.rep.ρ g v⟫_ℂ, ?_, ?_, ?_⟩
  · rw [← π.diagonal_rep]
    exact ⟨_,rfl⟩
  · exact fun g k hk => congrArg _ (right_orbit hv g hk)
  · simp [inner_self_eq_norm_sq_to_K, h1]

namespace Zonal

open Langlands

lemma realize (hf : Zonal π f) :
    ∃ v ∈ π.rep.fixed (maxK n K), ‖v‖ = 1 ∧ ∀ g, f g = ⟪v, π.rep.ρ g v⟫_ℂ := by
  obtain ⟨v,hv⟩ := (show f ∈ π.rep.diagonal by rw [π.diagonal_rep]; exact hf.diagonal)
  have hi : ⟪v,v⟫_ℂ = 1 := by simpa using (congrFun hv 1).trans hf.one
  have hn : ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simpa [inner_self_eq_norm_sq_to_K] using congrArg norm hi
  refine ⟨v, fun k hk => ?_, hn, fun g => (congrFun hv g).symm⟩
  symm
  apply (inner_eq_one_iff_of_norm_eq_one (𝕜:=ℂ) hn ((π.unitary _ _).trans hn)).mp
  simpa [← hv, hn] using hf.right 1 hk

lemma spherical (hf : Zonal π f) : π.Spherical := by
  obtain ⟨v,hv,h1,_⟩ := hf.realize
  intro hb
  rw [hb, Submodule.mem_bot] at hv
  simp [hv] at h1

lemma norm_le (hf : Zonal π f) (g) : ‖f g‖ ≤ 1 := by
  obtain ⟨v,-,h1,h⟩ := hf.realize
  rw [h]
  exact (norm_inner_le_norm ..).trans (by rw [π.unitary, h1, one_mul])

lemma conj_apply (hf : Zonal π f) (g) : conj (f g) = f g⁻¹ := by
  obtain ⟨v,-,-,h⟩ := hf.realize
  let e : π.rep →ₗᵢ[ℂ] π.rep := ⟨_, π.unitary g⟩
  rw [h, h, inner_conj_symm, ← e.inner_map_map v]
  change _ = ⟪π.rep.ρ g v, π.rep.ρ g (π.rep.ρ g⁻¹ v)⟫_ℂ
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

lemma left (hf : Zonal π f) (g) {k} (hk : k ∈ maxK n K) : f (k * g) = f g := by
  apply (starRingEnd ℂ).injective
  rw [hf.conj_apply, hf.conj_apply, mul_inv_rev, hf.right _ ((maxK n K).inv_mem hk)]

lemma scalar (hf : Zonal π f) (H : HilbBase n K) (z : Kˣ) (g) :
    f (MGL.scalar (Fin n) z * g) = (π.central z : ℂ) * f g := by
  obtain ⟨v,-,-,h⟩ := hf.realize
  rw [h, h, map_mul, mul_apply_eq_comp, H.central, inner_smul_right]

lemma dual (hf : Zonal π f) : Zonal π.dual (fun g => conj (f g)) := by
  refine ⟨?_,fun g k hk => congrArg _ (hf.right g hk),by simp [hf.one]⟩
  rw [π.diagonal_dual]
  exact ⟨_,hf.diagonal,rfl⟩

variable [LocalFld K]

lemma twist (hf : Zonal π f) {χ : LocalChar K} (hχ : χ.Unramified) (hu : χ.IsUnitary) :
    Zonal (π.detTwist χ hu) (fun g => (χ (MGL.det g):ℂ) * f g) := by
  refine ⟨?_,?_,by simp [hf.one]⟩
  · rw [π.diagonal_detTwist]
    exact ⟨_,hf.diagonal,rfl⟩
  · intro g k hk
    dsimp only
    rw [map_mul, map_mul, hf.right g hk,
      hχ (MGL.det k) (MGL.norm_det_of_mem_maxK hk), mul_one]

variable [IsUltrametricDist K]

lemma hecke_eq (hf : Zonal π f) (H : HilbBase n K) (r)
    {v : π.rep} (hv : v ∈ π.rep.fixed (maxK n K)) :
    hecke r (fun g => π.rep.ρ g v) = hecke r f • v := by
  obtain ⟨w,hw,h1,h⟩ := hf.realize
  have hne : w ≠ 0 := by intro he; simp [he] at h1
  have hfixed : hecke r (fun g => π.rep.ρ g w) ∈ π.rep.fixed (maxK n K) := by
    intro k hk
    simpa [hecke, map_sum, mul_apply_eq_comp] using (right_orbit hw).hecke_left r hk
  obtain ⟨c,hc⟩ := H.line π hw hne hfixed
  obtain ⟨d,rfl⟩ := H.line π hw hne hv
  have he : hecke r f = c := by
    simpa [hecke, h, inner_sum, inner_smul_right, h1]
      using congrArg (fun x => ⟪w,x⟫_ℂ) hc
  rw [he, smul_comm, ← hc]
  simp [hecke, Finset.smul_sum]

lemma hasSatake_iff (hf : Zonal π f) (H : HilbBase n K) (A) :
    π.rep.HasSatake A ↔ A.card = n ∧ ∀ r ≤ n, eigen n K A r = hecke r f := by
  constructor
  · intro ha
    refine ⟨ha.card, fun r hr => ?_⟩
    obtain ⟨w,hw,h1,_⟩ := hf.realize
    have hne : w ≠ 0 := by intro he; simp [he] at h1
    exact smul_left_injective ℂ hne ((ha.hecke r hr hw).symm.trans (hf.hecke_eq H r hw))
  · rintro ⟨hc,h⟩
    exact ⟨hc,fun r hr _ hv => (hf.hecke_eq H r hv).trans (by rw [h r hr])⟩

end Zonal

variable [LocalFld K] [IsUltrametricDist K]

lemma sqrt_q_ge (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    1 ≤ Real.sqrt (resCard K) := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast (one_lt_resCard K).le)

lemma sqrt_q_ne (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K] :
    (Real.sqrt (resCard K) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le zero_lt_one (sqrt_q_ge K)).ne'

lemma ext_eigen {A B : Multiset ℂ} (ha : A.card = n) (hb : B.card = n)
    (h : ∀ r ≤ n, eigen n K A r = eigen n K B r) : A = B := by
  refine Multiset.eq_of_esymm_eq _ _ (ha.trans hb.symm) ?_
  rw [ha]
  intro r _ hr
  exact mul_left_cancel₀ (pow_ne_zero _ (sqrt_q_ne K)) (h r hr)

namespace Zonal

variable (hf : Zonal π f) (H : HilbBase n K)
include hf H

lemma satake_eq_of {A} (ha : π.rep.HasSatake A) :
    π.rep.HasSatake π.satake ∧ π.satake = A := by
  have hex : ∃ B, π.rep.HasSatake B := ⟨_,ha⟩
  have hb : π.rep.HasSatake π.satake := by
    rw [HilbDual.satake, dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨hb,ext_eigen (K:=K) hb.card ha.card ?_⟩
  rw [hf.hasSatake_iff H] at ha hb
  intro r hr
  rw [ha.2 r hr, hb.2 r hr]

lemma satake_bound :
    π.rep.HasSatake π.satake ∧
      (∀ z ∈ π.satake, ‖z‖ ≤ (resCard K : ℝ) ^ rootBound n) := by
  let q : ℝ := resCard K
  have hq : 2 ≤ q := by unfold q; exact_mod_cast one_lt_resCard K
  let c := fun r => hecke r f / (Real.sqrt q : ℂ) ^ (r * (n-r))
  have c0 : c 0 = 1 := by simp [c, hf.right.hecke_zero, hf.one]
  have cb (r) (_hr : r ≤ n) : ‖c r‖ ≤ q ^ (n + n*n) := calc
    _ ≤ ‖hecke r f‖ := by
      simp only [c, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg q)]
      exact div_le_self (norm_nonneg _) (one_le_pow₀ (sqrt_q_ge K))
    _ ≤ ∑ _W : Cell n K r, (1 : ℝ) := norm_sum_le_of_le _ (fun _ _ => hf.norm_le _)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      unfold q
      exact_mod_cast card_cell_bound n K r
  obtain ⟨A,ha,hc,hb⟩ := exists_esymm n c c0 cb
  have has : π.rep.HasSatake A := by
    refine (hf.hasSatake_iff H _).mpr ⟨ha, fun r hr => ?_⟩
    rw [eigen, hc r hr]
    exact mul_div_cancel₀ _ (pow_ne_zero _ (sqrt_q_ne K))
  obtain ⟨h,e⟩ := hf.satake_eq_of H has
  refine ⟨h, ?_⟩
  rw [e]
  intro z hz
  refine (hb _ hz).trans ?_
  change _ ≤ q ^ (_+1)
  rw [pow_succ]
  have hp : 1 ≤ q ^ (n + n*n) := one_le_pow₀ (by linarith)
  nlinarith only [hq, hp]

lemma card : π.satake.card = n :=
  (hf.satake_bound H).1.card

lemma eigen_eq (r) (hr : r ≤ n) : eigen n K π.satake r = hecke r f :=
  ((hf.hasSatake_iff H _).mp (hf.satake_bound H).1).2 r hr

lemma prod : π.satake.prod = (π.central (uniformizer K) : ℂ) := by
  have h : π.satake.esymm n = π.satake.prod := by
    simpa only [hf.card H] using π.satake.esymm_card
  have e := hf.eigen_eq H n le_rfl
  rw [hf.right.hecke_top, ← mul_one (MGL.scalar _ _), hf.scalar H, hf.one] at e
  simpa [eigen, h] using e

omit [LocalFld K] [IsUltrametricDist K] in
lemma unramified : LocalChar.Unramified π.central := by
  intro z hz
  have hk : MGL.scalar (Fin n) z ∈ maxK n K :=
    (MGL.diag_mem_maxK (fun _ => z)).mpr (fun _ => hz)
  have e := hf.scalar H z 1
  rw [hf.left _ hk, hf.one, mul_one] at e
  exact Units.ext e.symm

end Zonal

end OAI.NumberTheory.Langlands.Satake
