module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalProbe
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalWhittaker
import OAI.NumberTheory.Transcendence.Modularity.Aut.GDecomp
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Character types on principal congruence subgroups and Kirillov model

An elliptic character type forcing supercuspidality; a unipotent
character type giving Whittaker uniqueness via an elementary
Gelfand argument.
Kirillov model, annular detection, uniform dimension bounds,
depletion with level control, existence of K1 vectors.
-/

@[expose] public section
noncomputable section

open Nat (Primes)
open Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.Modularity.GLq

variable {q : Primes} {m : ℕ}

def slab (i j : Fin 2) {t : ℚ_[q]} (ht : ‖t‖ * (r q ^ m)^2 ≤ 1) :
    SmChar (Kp q m) where
  toFun g := ψ q (t * (g.val i j - (1 : GLq q) i j))
  map_one' := by simp
  map_mul' g h := by
    rw [← AddChar.map_add_eq_mul, ψ_eq, ← mul_add, ← mul_sub, norm_mul]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) ht
    have e : ((g * h).val.val - 1) - ((g.val.val - 1) + (h.val.val - 1)) =
        (g.val.val - 1) * (h.val.val - 1) := by
      change (_ * _ - 1) - _ = _
      rw [sub_mul, one_mul, mul_sub, mul_one]; abel
    change ‖(((g * h).val.val - 1) - ((g.val.val - 1) + (h.val.val - 1))) i j‖ ≤ _
    rw [e, Matrix.mul_apply, Fin.sum_univ_two]
    refine (Padic.nonarchimedean ..).trans (max_le ?_ ?_)
    all_goals
      rw [norm_mul, pow_two]
      exact mul_le_mul ((mem_Kp ..).mp g.prop |>.2 i _) ((mem_Kp ..).mp h.prop |>.2 _ j)
        (norm_nonneg _) (pow_nonneg (r_pos q).le _)
  lc' := (lc_ψ q).comp_continuous (by fun_prop)

/-! ## Elliptic character -/

open Matrix.GeneralLinearGroup (val_det_apply)
open PadicInt (toZMod)

theorem anisotropic (q : Primes) :
    ∃ C : ℚ_[q], ‖C‖ ≤ 1 ∧ ∀ k ∈ K q, ‖k 1 1*(k 1 1 - k 1 0) - C*k 1 0^2‖ = 1 := by
  have h : ¬ Function.Injective (fun r : ZMod q => r * (r - 1)) :=
    fun h => zero_ne_one (h (a₁ := 0) (a₂ := 1) (by simp))
  rw [Finite.injective_iff_surjective, Function.Surjective] at h
  push Not at h
  obtain ⟨C, h⟩ := h
  obtain ⟨c, hc⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := q)) C
  refine ⟨c, c.prop, ?_⟩
  intro k hk
  obtain ⟨k,rfl⟩ : ∃ l, incl q l = k := ⟨_, incl_integral q ⟨_,hk⟩⟩
  rw [incl_apply, incl_apply, ← PadicInt.coe_sub, ← PadicInt.coe_mul, ← PadicInt.coe_pow,
    ← PadicInt.coe_mul, ← PadicInt.coe_sub]
  apply PadicInt.isUnit_iff.mp
  by_contra hbad
  have he := IsLocalRing.mem_maximalIdeal _ |>.mpr hbad
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_mul, map_sub, map_mul, map_pow, hc] at he
  by_cases h0 : toZMod (k 1 0) = 0
  · simp [h0] at he
    exact (k.det.isUnit.map toZMod).ne_zero (by simp [Matrix.det_fin_two, he, h0])
  · apply h (toZMod (k 1 1) / toZMod (k 1 0))
    field_simp
    linear_combination he

theorem cocycle_n (k : GLq q) (x : ℚ_[q]) :
    (k⁻¹ * n q (x*k.det.val) * k).val =
      !![1+x*k 1 1*k 1 0, x*k 1 1^2;
         -(x*k 1 0^2), 1-x*k 1 1*k 1 0] := by
  apply k.isUnit.mul_right_inj.mp
  rw [← Units.val_mul, ← mul_assoc, mul_inv_cancel_left]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

theorem exists_elliptic (q : Primes) {m : ℕ} (hm : 0 < m) :
    ∃ ξ : SmChar (Kp q m), (∀ g, ξ g ^ (q : ℕ) = 1) ∧
      ∀ k ∈ K q, ∃ (g : Kp q m) (y : ℚ_[q]), k * g.val = n q y * k ∧ ξ g ≠ 1 := by
  obtain ⟨C,hC,han⟩ := anisotropic q
  let x : ℚ_[q] := (q : ℚ_[q])^m
  let z := x*q
  have hp := pow_pos (r_pos q) m
  have hx : ‖x‖ = r q ^ m := by rw [norm_pow, norm_q]
  have hz : ‖z‖ = r q ^ m * r q := by rw [norm_mul,hx,norm_q]
  have hzp : 0 < ‖z‖ := hz ▸ mul_pos hp (r_pos _)
  have h (t : ℚ_[q]) (ht : ‖t‖ ≤ 1) : ‖t/z‖ * (r q ^ m)^2 ≤ 1 := by
    rw [norm_div, div_mul_eq_mul_div, div_le_one hzp]
    refine (mul_le_of_le_one_left (sq_nonneg _) ht).trans ?_
    rw [sq, hz]
    exact mul_le_mul_of_nonneg_left (by simpa using r_antitone q (show 1 ≤ m from hm)) hp.le
  have hs (i j) (t : ℚ_[q]) (ht : ‖t‖ ≤ 1) (g : Kp q m) :
      (slab i j (h t ht)) g ^ (q : ℕ) = 1 := by
    change ψ q _ ^ _ = _
    rw [← AddChar.map_nsmul_eq_pow, ψ_one, nsmul_eq_mul, div_mul_eq_mul_div, ← mul_div_assoc,
        norm_div, div_le_one hzp, norm_mul, norm_q, norm_mul, hz, mul_comm]
    gcongr
    · exact (r_pos _).le
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans ((mem_Kp ..).mp g.prop |>.2 i j)
  refine ⟨slab 0 1 (h 1 (by simp)) * slab 0 0 (h (-1) (by simp)) * slab 1 0 (h C hC), ?_, ?_⟩
  · intro g
    rw [SmChar.mul_apply, SmChar.mul_apply, mul_pow, mul_pow, hs _ _ _ (by simp),
      hs _ _ _ (by simp), hs _ _ _ hC, one_mul, one_mul]
  intro k hk
  have hg := (Kp_normal q m hk)
  have hy : n q (x*k.det.val) ∈ Kp q m := by
    rw [n_mem_Kp,norm_mul,((mem_K ..).mp hk).2,mul_one,hx]
  refine ⟨⟨_, (Subgroup.mem_normalizer_iff''.mp hg _).mp hy⟩, x*k.det.val, ?_, ?_⟩
  · simp [mul_assoc]
  · rw [SmChar.mul_apply, SmChar.mul_apply]
    change ψ q _ * ψ q _ * ψ q _ ≠ _
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, Ne, ψ_one, not_le, cocycle_n]
    have hlt : 1 < ‖x*(k 1 1*(k 1 1 - k 1 0) - C*k 1 0^2)/z‖ := by
      rw [norm_div, lt_div_iff₀ hzp, hz, norm_mul, hx, han k hk, mul_one, one_mul]
      exact mul_lt_of_lt_one_right hp (r_lt q)
    apply lt_of_lt_of_eq hlt
    apply congrArg norm
    simp; ring

theorem force_super (q) (m : ℕ) (hm : 0 < m) (hK : (Kp q m).IsCO) :
    ∃ (χ : Kp q m →* ℂ) (hc : IsLocallyConstant χ),
      (∀ g, χ g ^ (q : ℕ) = 1) ∧
      ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
        0 < (Test.ofChar hK χ hc).mult π → Super π := by
  obtain ⟨ξ, hξ, he⟩ := exists_elliptic q hm
  refine ⟨ξ, ξ.lc, hξ, fun π h hp => ?_⟩
  by_contra hn
  obtain ⟨α,β,f,hf⟩ := exists_occurs hn
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ((Project.mult ξ hK h.adm).mp hp)
  apply hne
  apply h.irred.injective hf
  rw [map_zero]
  apply ps_ext
  intro x
  obtain ⟨b,hb,k,hk,rfl⟩ := iwasawa q x
  rw [map_zero, psEval_B ⟨b,hb⟩]
  apply mul_eq_zero_of_right
  obtain ⟨g,y,he',hne⟩ := he k hk
  by_contra hn
  apply hne
  apply mul_right_cancel₀ hn
  have hg : π.ρ g v = ξ g • v := hv g
  rw [one_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← hg, f.map_ρ, psEval_ρ, he', psEval_n]

namespace Gelfand

def τ (g : GLq q) : GLq q :=
  Matrix.GeneralLinearGroup.mk'' !![g 1 1, g 0 1; g 1 0, g 0 0]
    (by simpa [Matrix.det_fin_two,mul_comm] using g.det.isUnit)

@[simp] theorem τ_val (g : GLq q) :
    (τ g).val = !![g 1 1, g 0 1; g 1 0, g 0 0] := rfl

@[simp] theorem τ_τ (g : GLq q) : τ (τ g) = g := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem τ_mul (g h : GLq q) : τ (g*h) = τ h * τ g := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def μ (q : Primes) (m : ℕ) : ℚ_[q]ˣ := ((πq q ^ m)^2)⁻¹

theorem norm_μ (q : Primes) (m : ℕ) : ‖(μ q m).val‖ = ((r q ^ m)^2)⁻¹ := by
  simp [μ, r_def]

def ξ (q : Primes) (m : ℕ) : SmChar (Kp q m) :=
  slab 0 1 (t := μ q m) (by rw [norm_μ, inv_mul_cancel₀ (by have := r_pos q; positivity)])

theorem ξ_apply (k : Kp q m) : ξ q m k = ψ q ((μ q m).val * k.val 0 1) := by
  change ψ q _ = _
  simp

def radius (g : GLq q) : ℝ := max (max ‖g 1 1‖ ‖g 0 0‖) ‖g 1 0‖

theorem radius_pos (g : GLq q) : 0 < radius g := by
  by_contra! h
  simp [radius] at h
  exact g.det.ne_zero (by simp [Matrix.det_fin_two,h])

theorem gap_small (hm : 0 < m) (g : GLq q)
    (hi : ∀ k l : Kp q m, k.val * g = g * l.val → ξ q m k = ξ q m l) :
    ‖g 1 1 - g 0 0‖ ≤ r q ^ m * radius g := by
  have rp := radius_pos g
  obtain ⟨u,hu⟩ : ∃ u : ℚ_[q], ‖u‖ = radius g := by
    rw [radius]
    rcases max_choice (max ‖g 1 1‖ ‖g 0 0‖) ‖g 1 0‖ with h|h
    · rw [h]
      rcases max_choice ‖g 1 1‖ ‖g 0 0‖ with h|h <;> exact ⟨_,h.symm⟩
    · exact ⟨_,h.symm⟩
  let t := (q : ℚ_[q])^m / u
  have ht : ‖t‖ * radius g = r q ^ m := by
    rw [norm_div,norm_pow,norm_q,hu,div_mul_cancel₀ _ rp.ne']
  have h (x : ℚ_[q]) (hx : ‖x‖ ≤ radius g) : ‖t*x‖ ≤ r q ^ m := by
    rw [norm_mul,← ht]
    gcongr
  have hc := h _ (le_max_right _ _)
  have hl := hc.trans_lt (pow_lt_one₀ (r_pos q).le (r_lt q) hm.ne')
  have hd : ‖1 + t*g 1 0‖ = 1 := by
    rw [Padic.add_eq_max_of_ne (by rw [norm_one]; exact hl.ne'), norm_one,max_eq_left hl.le]
  let z : ℚ_[q]ˣ := Units.mk0 _ (norm_ne_zero_iff.mp (hd ▸ one_ne_zero))
  have hz : ‖z.val - 1‖ ≤ r q ^ m := by simpa [z] using hc
  have h₁ := (d_mem_Kp q m z).mpr ⟨hd,hz⟩
  have h₂ := (a_mem_Kp q m z).mpr ⟨hd,hz⟩
  specialize hi ⟨_,(Kp q m).mul_mem h₁ ((n_mem_Kp ..).mpr
    (h _ (le_max_of_le_left (le_max_right ..))))⟩
    ⟨_,(Kp q m).mul_mem ((n_mem_Kp ..).mpr (h _ (le_max_of_le_left (le_max_left ..)))) h₂⟩
    (by ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two,z] <;> ring)
  simp [ξ_apply,Matrix.mul_apply, Fin.sum_univ_two] at hi
  have hb := (ψ_eq ..).mp hi.symm
  have rp' := pow_pos (r_pos q) m
  rw [← mul_sub, ← mul_sub, norm_mul,norm_μ,norm_mul,
    inv_mul_le_iff₀ (sq_pos_of_pos rp'), mul_one] at hb
  apply (mul_le_mul_iff_right₀ rp').mp
  calc
    _ = ‖t‖ * ‖g 1 1 - g 0 0‖ * radius g := by rw [← ht]; ring
    _ ≤ _ := by rw [← mul_assoc, ← sq]; gcongr

theorem to_τ (hm : 0 < m) (g : GLq q)
    (hi : ∀ k l : Kp q m, k.val * g = g * l.val → ξ q m k = ξ q m l) :
    ∃ k l : Kp q m, k.val * g = τ g * l.val ∧ ξ q m k = ξ q m l := by
  have hb := gap_small hm g hi
  have rp := radius_pos g
  rcases show radius g = _ ∨ radius g = _ from (max_choice _ _).symm with hc|hda
  · let t := (g 1 1 - g 0 0) / g 1 0
    have hn : n q t ∈ Kp q m := by
      rw [n_mem_Kp,norm_div,← hc,div_le_iff₀ rp]
      exact hb
    have hne : g 1 0 ≠ 0 := norm_ne_zero_iff.mp (hc ▸ rp.ne')
    refine ⟨⟨_,hn⟩, ⟨_,hn⟩, ?_, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,t] <;> field_simp <;> ring
  · have he : ‖g 1 1‖ = ‖g 0 0‖ := by
      by_contra hn
      rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rwa [norm_neg]),norm_neg,← hda] at hb
      exact not_lt_of_ge hb (mul_lt_of_lt_one_left rp
        (pow_lt_one₀ (r_pos q).le (r_lt q) hm.ne'))
    rw [he, max_self] at hda
    have hne : g 0 0 ≠ 0 := norm_ne_zero_iff.mp (hda ▸ rp.ne')
    have hd : ‖g 1 1 / g 0 0‖ = 1 := by rw [norm_div,he,← hda, div_self rp.ne']
    let u : ℚ_[q]ˣ := Units.mk0 _ (norm_ne_zero_iff.mp (hd ▸ one_ne_zero))
    have huz : ‖g 1 1 / g 0 0 - 1‖ ≤ r q ^ m := by
      rw [div_sub_one hne,norm_div,← hda,div_le_iff₀ rp]
      exact hb
    refine ⟨⟨_,(a_mem_Kp q m u).mpr ⟨hd,huz⟩⟩,⟨_,(d_mem_Kp q m u).mpr ⟨hd,huz⟩⟩, ?_,
      by simp [ξ_apply]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two,u] <;> field_simp

abbrev P (π : Rep.{0} ℂ (GLq q)) (m) := Project.space π (ξ q m)
abbrev e (π : Rep.{0} ℂ (GLq q)) (m) := Project.proj π (ξ q m)

variable {π : Rep.{0} ℂ (GLq q)} {v w : π}

theorem reflect (hm : 0 < m) (hv : v ∈ P π m) (g) :
    e π m (π.ρ g v) = e π m (π.ρ (τ g) v) := by
  let F (g) := e π m (π.ρ g v)
  have move (k l : Kp q m) (g h) (he : k.val * g = h * l.val) :
      ξ q m k • F g = ξ q m l • F h := by
    have hl : π.ρ l v = ξ q m l • v := hv l
    unfold F e
    rw [← Project.proj_act, ← act_mul, he, act_mul, hl, map_smul,map_smul]
  have aux (g) (hne : F g ≠ 0) : F g = F (τ g) := by
    obtain ⟨k,l,he,he'⟩ := to_τ hm g fun k l he => (smul_left_inj hne).mp (move k l _ _ he)
    have h := move k l _ _ he
    rwa [he', smul_right_inj (by simp)] at h
  by_cases h : F g = 0
  · by_cases h' : F (τ g) = 0
    · exact h.trans h'.symm
    · simpa using (aux _ h').symm
  exact aux _ h

theorem reflect_linear (π : Rep.{0} ℂ (GLq q)) (hm : 0 < m) (x) :
    ∃ D : Module.End ℂ π, ∀ v ∈ P π m, ∀ g,
      e π m (π.ρ (τ g) (π.ρ.asAlgebraHom x v)) = D (π.ρ g v) := by
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    refine ⟨e π m ∘ₗ π.ρ (τ h), fun v hv g => ?_⟩
    rw [Representation.asAlgebraHom_of, ← act_mul, reflect hm hv,
        τ_mul, τ_τ, act_mul, LinearMap.comp_apply]
  | add x y hx hy =>
    obtain ⟨D,hD⟩ := hx
    obtain ⟨E,hE⟩ := hy
    refine ⟨D+E,fun v hv g => ?_⟩
    rw [map_add, LinearMap.add_apply, map_add, map_add, hD v hv, hE v hv, LinearMap.add_apply]
  | smul c x hx =>
    obtain ⟨D,hD⟩ := hx
    refine ⟨c • D, fun v hv g => ?_⟩
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, hD v hv, LinearMap.smul_apply]

/-- Multiplicity one: a functional nonzero on the type is injective there.

Indeed all compressed operators are reflection-symmetric. A group-algebra
element killing nonzero `w` in the type thus compresses to zero: its
reflection followed by projection kills the orbit of `w`, hence everything.
Now use density to prescribe a rank-one action on the type.
-/
theorem separation (h : π.IsAI) (hm : 0 < m) (f : π →ₗ[ℂ] ℂ)
    (hv : v ∈ P π m) (hw : w ∈ P π m) (hfv : f v ≠ 0) (hfw : f w = 0) :
    w = 0 := by
  by_contra hn
  have hc := co_Kp q m
  have := Project.finite (ξ q m) hc h.adm
  obtain ⟨x,hx⟩ := h.density (P π m) ((f.smulRight w) ∘ₗ (P π m).subtype)
  have hxw : π.ρ.asAlgebraHom x w = f w • w := hx ⟨_,hw⟩
  have hxv : π.ρ.asAlgebraHom x v = f v • w := hx ⟨_,hv⟩
  obtain ⟨D,hD⟩ := reflect_linear π hm x
  have hker : ⊤ ≤ LinearMap.ker D := by
    rw [← h.irred.cyclic_span hn, Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ← hD w hw, hxw,hfw,zero_smul,map_zero,map_zero]
  specialize hD v hv (τ 1)
  rw [LinearMap.mem_ker.mp (hker Submodule.mem_top), τ_τ, act_one,
      hxv, map_smul, show e π m w = w from Project.proj_eq _ hc h.smooth hw] at hD
  exact smul_ne_zero hfv hn hD

def pull (π : Rep.{0} ℂ (GLq q)) (m : ℕ) (v : π) : π :=
  e π m (π.ρ (a q (μ q m))⁻¹ v)

theorem pull_mem (v : π) (m : ℕ) : pull π m v ∈ P π m :=
  Project.proj_mem π _ _

/-- Projection after conjugating the principal subgroup to stretch
its N direction preserves all Whittaker values in the original level. -/
theorem pull_whitt (hm : 0 < m) (h : π.IsSmooth) {f} (hf : IsWhitt π f)
    (hv : v ∈ π.Fixed (Kp q m)) :
    (f ∘ₗ π.ρ (a q (μ q m))) (pull π m v) = f v := by
  apply Project.apply_proj _ (co_Kp ..) h
  rintro ⟨k,hk⟩
  obtain ⟨x,y,s,t,hx,hy,hs,ht,hs',ht',rfl⟩ := gauss_Kp q k hm hk
  have hn := (n_mem_Kp ..).mpr hx
  have ha := (a_mem_Kp ..).mpr ⟨hs,hs'⟩
  have hd := (d_mem_Kp ..).mpr ⟨ht,ht'⟩
  have hl := (l_mem_Kp ..).mpr hy
  have hl' : l q (((μ q m)⁻¹).val * y) ∈ Kp q m := by
    rw [l_mem_Kp,norm_mul,Units.val_inv_eq_inv_val,norm_inv,norm_μ,inv_inv]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
      (pow_nonneg (r_pos _).le _) (r_pow_le q m))).trans hy
  have comm : a q (μ q m) * a q s = a q s * a q (μ q m) := by
    rw [← map_mul, mul_comm, map_mul]
  rw [LinearMap.comp_apply, ← act_mul, ← act_mul,
    ← mul_assoc _ (_ * _), ← mul_assoc _ (_ * _), ← mul_assoc, G2.a_n,
    mul_assoc _ _ (a q s), comm, ← mul_assoc _ _ (a q (μ q m)),
    mul_assoc _ _ (d q t), G2.a_d_comm, ← mul_assoc _ _ (a q (μ q m)),
    mul_assoc _ _ (l q y), G2.a_l, ← mul_assoc _ _ (a q (μ q m)), mul_inv_cancel_right,
    act_mul, (Rep.mem_Fixed π).mp hv _ hl', act_mul, (Rep.mem_Fixed π).mp hv _ hd,
    act_mul, (Rep.mem_Fixed π).mp hv _ ha,hf]
  change _ = ξ q m (⟨_,hn⟩ * ⟨_,ha⟩ * ⟨_,hd⟩ * ⟨_,hl⟩) • f v
  rw [map_mul (ξ q m),map_mul (ξ q m),map_mul (ξ q m)]
  simp [ξ_apply,smul_eq_mul]

end Gelfand

variable {π : Rep.{0} ℂ (GLq q)}

open Gelfand in
theorem IsWhitt.unique (h : π.IsAI) {f g} (hf : IsWhitt π f) (hn : f ≠ 0)
    (hg : IsWhitt π g) :
    ∃ c : ℂ, g = c • f := by
  obtain ⟨v,hfv⟩ := DFunLike.ne_iff.mp hn
  change f v ≠ 0 at hfv
  have ker (w) (hw : f w = 0) : g w = 0 := by
    obtain ⟨m,hm,hvl,hwl⟩ := ((eventually_gt_atTop (0 : ℕ)).and
      ((eventually_fixed h.smooth v).and (eventually_fixed h.smooth w))).exists
    have he := separation h hm (f ∘ₗ π.ρ (a q (μ q m))) (pull_mem v _) (pull_mem w _)
      ((pull_whitt hm h.smooth hf hvl).trans_ne hfv)
      ((pull_whitt hm h.smooth hf hwl).trans hw)
    rw [← pull_whitt hm h.smooth hg hwl, he,map_zero]
  refine ⟨g v / f v, DFunLike.ext _ _ fun w => ?_⟩
  have e := ker (f v • w - f w • v) (by simp [mul_comm])
  simp [sub_eq_zero] at e
  rw [LinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hfv]
  rw [mul_comm, e, mul_comm]

theorem Generic.detect (h : Generic π) {v : π} (hv : v ≠ 0) :
    ∃ f, IsWhitt π f ∧ ∃ y, f (π.ρ (a q y) v) ≠ 0 := by
  obtain ⟨y, hy⟩ := exists_coin_one h.smooth (mt h.eq_zero_of_n hv)
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hy
  refine ⟨ℓ ∘ₗ coin π 1, ?_, y, hℓ⟩
  intro x v
  rw [LinearMap.comp_apply,coin_n,map_smul,one_mul]
  rfl

theorem Generic.exists_functional (h : Generic π) : ∃ f, IsWhitt π f ∧ f ≠ 0 := by
  have := h.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0:π)
  obtain ⟨f,hf,y,hy⟩ := h.detect hv
  exact ⟨f,hf, DFunLike.ne_iff.mpr ⟨_,hy⟩⟩

theorem IsWhitt.kirillov (h : Generic π) {f} (hf : IsWhitt π f) (hn : f ≠ 0)
    {v : π} (hv : v ≠ 0) :
    ∃ y, f (π.ρ (a q y) v) ≠ 0 := by
  obtain ⟨g,hg,y,hy⟩ := h.detect hv
  obtain ⟨c,rfl⟩ := hf.unique h.ai hn hg
  exact ⟨y, fun e => hy (by rw [LinearMap.smul_apply, e, smul_zero])⟩

/-! ## Kirillov samples -/

namespace Kirillov

variable {f : π →ₗ[ℂ] ℂ} {v : π}

def ev (f : π →ₗ[ℂ] ℂ) (y) := f ∘ₗ π.ρ (a q y)

theorem ev_one (f : π →ₗ[ℂ] ℂ) : ev f 1 = f := by
  ext; rw [ev,LinearMap.comp_apply,map_one,act_one]

theorem ev_a (f : π →ₗ[ℂ] ℂ) (y z) (v) :
    ev f y (π.ρ (a q z) v) = ev f (y * z) v := by
  unfold ev; rw [map_mul,LinearMap.comp_apply,LinearMap.comp_apply,act_mul]

theorem ev_congr (f : π →ₗ[ℂ] ℂ) {y z} {w} (hw : π.ρ (a q w) v = v)
    (he : y * w = z) :
    ev f z v = ev f y v := by rw [← he, ← ev_a, hw]

theorem ev_n (hf : IsWhitt π f) (y x) (v) :
    ev f y (π.ρ (n q x) v) = ψ q (y.val * x) * ev f y v := by
  rw [ev,LinearMap.comp_apply,LinearMap.comp_apply, ← act_mul,G2.a_n,act_mul,hf]

theorem support (hf : IsWhitt π f) {s} (hv : NFix π s v)
    {y} (hy : ev f y v ≠ 0) : -s ≤ ordq q y := by
  rw [← coe_mem_disk, ← ψ_gen]
  apply mul_right_cancel₀ hy
  rw [one_mul, ← ev_n hf, hv _ (gen_disk ..)]

theorem ext (h : Generic π) (hf : IsWhitt π f) (hn : f ≠ 0)
    {w} (he : ∀ y, ev f y v = ev f y w) : v = w := by
  by_contra hne
  obtain ⟨y,hy⟩ := hf.kirillov h hn (sub_ne_zero.mpr hne)
  exact hy (show ev f y (v-w) = 0 by rw [map_sub,he,sub_self])

theorem nfix_of_support (h : Generic π) (hf : IsWhitt π f) (hn : f ≠ 0)
    {s} (hs : ∀ y, ev f y v ≠ 0 → -s ≤ ordq q y) :
    NFix π s v := by
  intro x hx
  apply ext h hf hn
  intro y
  rw [ev_n hf]
  by_cases hy : ev f y v = 0
  · rw [hy,mul_zero]
  rw [ψ_disk hx ((coe_mem_disk ..).mpr (hs y hy)), one_mul]

def annulus (q : Primes) (m : ℕ) : Set ℚ_[q]ˣ :=
  {y | ordq q y ∈ Set.Icc (-m : ℤ) m}

theorem detect (h : Generic π) (hf : IsWhitt π f) (hn : f ≠ 0)
    (hv : v ∈ π.Fixed (Kp q m)) (hne : v ≠ 0) :
    ∃ y ∈ annulus q m, ev f y v ≠ 0 := by
  by_contra! hf'
  apply hne
  apply h.eq_zero_of_level hv
  refine fun x hx => nfix_of_support h hf hn ?_ x ((mem_disk ..).mpr hx)
  intro y hy
  by_contra! hy'
  exact hy (hf' y ⟨support hf (nfix_Kp hv) hy, by omega⟩)

theorem compact_annulus (q : Primes) (m : ℕ) : IsCompact (annulus q m) := by
  have he : annulus q m = (fun p : ℤ_[q]ˣ × ℤ => uq q p.1 * πq q ^ p.2) ''
      (Set.univ ×ˢ Set.Icc (-m : ℤ) m) := by
    ext y
    constructor
    · exact fun hy => ⟨(_, _), ⟨Set.mem_univ _,hy⟩, uq_up_mul q y⟩
    · rintro ⟨⟨u,i⟩,⟨-,hi⟩,rfl⟩
      simpa [annulus] using hi
  rw [he]
  apply (isCompact_univ.prod (Set.finite_Icc _ _).isCompact).image
  exact ((continuous_uq q).comp continuous_fst).mul
    ((continuous_of_discreteTopology (f := fun i : ℤ => πq q ^ i)).comp continuous_snd)

theorem samples (q : Primes) (m t : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → ℚ_[q]ˣ), (∀ i, u i ∈ annulus q t) ∧
      ∀ y ∈ annulus q t, ∃! i, a q ((u i)⁻¹ * y) ∈ Kp q m := by
  let H := (Kp q m).comap (a q)
  have : DiscreteTopology (ℚ_[q]ˣ ⧸ H) :=
    QuotientGroup.discreteTopology_iff.mpr ((isOpen_Kp q m).preimage (by fun_prop))
  let I := (QuotientGroup.mk : _ → ℚ_[q]ˣ ⧸ H) '' annulus q t
  have hf : I.Finite := ((compact_annulus q t).image QuotientGroup.continuous_mk).finite_of_discrete
  choose u hu hu' using fun i : I => i.prop
  refine ⟨I, hf.fintype, u, hu, fun y hy =>
    ⟨⟨_,y,hy,rfl⟩, (QuotientGroup.eq (s := H) (a := u ⟨_,y,hy,rfl⟩) (b := y)).mp (hu' _),
      fun j hj => Subtype.ext ((hu' j).symm.trans (QuotientGroup.eq.mpr hj))⟩⟩

theorem dim_bounded (H : Subgroup (GLq q)) (ho : IsOpen (H : Set (GLq q))) :
    ∃ n, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π → Module.finrank ℂ (π.Fixed H) ≤ n := by
  obtain ⟨m,hm⟩ := (eventually_Kp_le H ho).exists
  obtain ⟨ι,hι,u,-,hu⟩ := samples q m m
  refine ⟨Module.finrank ℂ (ι → ℂ), fun π h => ?_⟩
  obtain ⟨f,hf,hn⟩ := h.exists_functional
  let L := (LinearMap.pi fun i => ev f (u i)) ∘ₗ (π.Fixed H).subtype
  apply LinearMap.finrank_le_finrank_of_injective (f := L)
  rw [injective_iff_map_eq_zero L]
  rintro ⟨v,hv⟩ he
  apply Subtype.ext
  by_contra hne
  have hv' := π.Fixed_anti hm hv
  obtain ⟨y,hy,hny⟩ := detect h hf hn hv' hne
  obtain ⟨i,hi,-⟩ := hu y hy
  apply hny
  rw [ev_congr f ((π.mem_Fixed).mp hv' _ hi) (mul_inv_cancel_left (u i) y)]
  exact congrFun he i

theorem mult_bounded (t : Test ℂ (GLq q)) :
    ∃ n, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π → t.mult π ≤ n := by
  obtain ⟨n,hn⟩ := dim_bounded t.ker t.ker_open
  exact ⟨t.n*n, fun π h => (t.mult_le h.adm).trans (Nat.mul_le_mul_left _ (hn π h))⟩

/-! ## Depletion -/

theorem compact_level {C : Set (GLq q)} (hc : IsCompact C) (m : ℕ) :
    ∃ t : ℕ, ∀ g ∈ C, ∀ k ∈ Kp q t, g⁻¹ * k * g ∈ Kp q m := by
  have ho : IsOpen {p : GLq q × GLq q | p.1⁻¹ * p.2 * p.1 ∈ Kp q m} :=
    (isOpen_Kp q m).preimage (by fun_prop)
  obtain ⟨u,w,-,hw,hu',hw',hm⟩ := generalized_tube_lemma hc (isCompact_singleton (x := 1)) ho
    (by rintro ⟨g,_⟩ ⟨-,rfl⟩; simp)
  obtain ⟨t,-,ht⟩ := (Kp_basis q).mem_iff.mp (hw.mem_nhds (hw' rfl))
  exact ⟨t, fun g hg k hk => @hm (g,k) ⟨hu' hg,ht hk⟩⟩

theorem ev_nav (hf : IsWhitt π f) (h : π.IsSmooth)
    {s} {y : ℚ_[q]ˣ} {z} (hyz : y.val - z ∈ disk q (-s)) (v) :
    ev f y (nav π z s v) = ev f y v := by
  rw [← nav_congr h hyz]
  exact apply_nav h _ fun x _ => ev_n hf y x v

theorem ev_nav_support (hf : IsWhitt π f) {s y z} (hy : ev f y (nav π z s v) ≠ 0) :
    y.val - z ∈ disk q (-s) := by
  rw [← ψ_gen, ψ_one, sub_mul, ← ψ_eq]
  apply mul_right_cancel₀ hy
  rw [← ev_n hf, n_nav π z (gen_disk ..), map_smul, smul_eq_mul]

theorem diag_coset (hm : 0 < m) (y z : ℚ_[q]ˣ) (hz : ‖z.val‖ = 1) :
    a q (z⁻¹ * y) ∈ Kp q m ↔ y.val - z.val ∈ disk q m := by
  rw [a_mem_Kp, mul_comm, ← div_eq_mul_inv, Units.val_div_eq_div_val,
      div_sub_one z.ne_zero, norm_div, norm_div,hz,div_one,div_one,mem_disk,zpow_natCast]
  exact and_iff_right_of_imp fun he => by
    by_contra hn
    have hlt := he.trans_lt (pow_lt_one₀ (r_pos q).le (r_lt q) hm.ne')
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rwa [norm_neg,hz]), norm_neg,hz] at hlt
    exact not_lt_of_ge (le_max_right ..) hlt

theorem annulus_zero (y) : y ∈ annulus q 0 ↔ ordq q y = 0 := by simp [annulus]

/-- Any occurring level gives a depleted vector (Kirillov function
the indicator of the units) with controlled level. Indeed any
nonzero invariant has an annular witness. Translate so the witness
point moves to a specified unit. Now we can excise a small disk
there, by twisted projection along N, all operations uniformly
bounded. Repeat on a disjoint finite disk cover of the units. -/
theorem deplete (q) (m : ℕ) :
    ∃ t, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π → π.Fixed (Kp q m) ≠ ⊥ →
      ∀ f, IsWhitt π f → f ≠ 0 →
      ∃ v ∈ π.Fixed (Kp q t), ∀ y,
        f (π.ρ (a q y) v) = if ordq q y = 0 then 1 else 0 := by
  let s : ℤ := -(↑(m+1 : ℕ))
  obtain ⟨t,ht⟩ := compact_level
    (((compact_disk q s).prod (compact_annulus q m)).image
      (show Continuous (fun p => n q p.1 * a q p.2) by fun_prop)) m
  refine ⟨t, fun π h hp f hf hn => ?_⟩
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨z,hz,hzv⟩ := detect h hf hn hv hne
  obtain ⟨ι,hι,u,hu,hu'⟩ := samples q (m+1) 0
  have u0 i := (annulus_zero _).mp (hu i)
  let w (i) := nav π (u i).val s (π.ρ (a q ((u i)⁻¹ * z)) v)
  have hw (i) : w i ∈ π.Fixed (Kp q t) := nav_mem h.smooth _ (fun x hx => by
    rw [← act_mul]
    exact act_fixed (ht _ ⟨(x,_), ⟨hx, by simpa [annulus,u0] using hz⟩,rfl⟩) hv) _
  refine ⟨(ev f z v)⁻¹ • ∑ i, w i, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => hw i),
    fun y => ?_⟩
  change ev f y _ = _
  rw [map_smul,map_sum,smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hzv]
  have coset i := diag_coset (Nat.succ_pos m) y (u i) ((ordq_zero ..).mp (u0 i))
  have mem i (hi : ev f y (w i) ≠ 0) := (coset i).mpr (by
    simpa only [s,neg_neg] using ev_nav_support hf hi)
  split_ifs with hy
  · obtain ⟨i,hi,huniq⟩ := hu' y ((annulus_zero _).mpr hy)
    rw [mul_one, Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hji => by
      by_contra hj; exact hji (huniq j (mem j hj)))]
    unfold w
    rw [ev_nav hf h.smooth (by simpa only [s,neg_neg] using (coset i).mp hi), ev_a]
    exact ev_congr f ((π.mem_Fixed).mp hv _ (Kp_anti q (Nat.le_succ m) hi)) (by ac_rfl)
  · rw [mul_zero]
    apply Finset.sum_eq_zero
    intro i _
    by_contra hi
    have e := (ordq_zero ..).mpr ((a_mem_Kp ..).mp (mem i hi)).1
    exact hy (by simpa [u0] using e)

theorem kOne_bounded (q) (m : ℕ) :
    ∃ j, ∀ (π : Rep.{0} ℂ (GLq q)), Generic π →
      π.Fixed (Kp q m) ≠ ⊥ → π.Fixed (K1 q j) ≠ ⊥ := by
  obtain ⟨t,ht⟩ := deplete q m
  refine ⟨t+1, fun π h hp => ?_⟩
  obtain ⟨f,hf,hn⟩ := h.exists_functional
  obtain ⟨v,hv,he⟩ := ht π h hp f hf hn
  change ∀ y, ev f y v = _ at he
  have hN : NFix π 0 v := nfix_of_support h hf hn fun y hy => by
    rw [he] at hy
    split_ifs at hy with hy'
    · simp [hy']
    exact False.elim (hy rfl)
  have hk : v ∈ π.Fixed (K1 q (t+1)) := by
    rw [π.mem_Fixed]
    intro g hg
    obtain ⟨x,y,s,u,hx,hy,hs,hu,hu',rfl⟩ := gauss_K1 q g (Nat.succ_pos _) hg
    have ha : π.ρ (a q s) v = v := ext h hf hn (fun z => by
      rw [ev_a,he,he,ordq_mul,(ordq_zero ..).mpr hs,add_zero])
    have hfix := (π.mem_Fixed).mp (π.Fixed_anti (Kp_anti q (Nat.le_succ t)) hv)
    rw [act_mul,hfix _ ((l_mem_Kp ..).mpr hy),act_mul,hfix _ ((d_mem_Kp ..).mpr ⟨hu,hu'⟩),
      act_mul,ha, hN _ ((mem_disk_zero ..).mpr hx)]
  intro h0
  rw [h0,Submodule.mem_bot] at hk
  simpa [hk] using he 1

end Kirillov

theorem Generic.kOne_exists (h : Generic π) :
    ∃ n, π.Fixed (K1 q n) ≠ ⊥ := by
  have := h.nontrivial
  obtain ⟨v,hv⟩ := exists_ne (0:π)
  obtain ⟨m,-,hm⟩ := exists_Kp_level h.smooth v
  obtain ⟨j,hj⟩ := Kirillov.kOne_bounded q m
  exact ⟨j,hj π h (fun he => hv (Submodule.mem_bot _ |>.mp (he ▸ hm)))⟩

theorem Levels.assemblyStep : Levels where
  kOne_exists := Generic.kOne_exists
  kOne_bounded := Kirillov.kOne_bounded
  i_of_U _ _ hp := hp.i_of_U
  kOne_one _ _ hp hu := hp.fixed_K1 hu Nat.one_pos
  dim_bounded := Kirillov.dim_bounded
  mult_bounded := Kirillov.mult_bounded

end OAI.NumberTheory.Transcendence.Modularity.GLq
