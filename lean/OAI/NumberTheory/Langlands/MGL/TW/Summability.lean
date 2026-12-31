module

public import OAI.NumberTheory.Langlands.MGL.TW.Weights
public import OAI.NumberTheory.Langlands.MGL.ThetaLemmas
public import OAI.NumberTheory.Langlands.UnipPeriodAPI

/-!
# Summability of Whittaker series

We avoid dyadic box counting. Suppose some power H⁻ᴬ of the GL height
is summable on rational points. We push it down along left cosets modulo
rational N, as a fixed majorant. For a Whittaker function f (usually
including last-row weight), and determinant exponent s, a strong enough
bound on the diagonal-times-compact implies a global estimate:

`Q(g)^d |f(γg)| δ(g)^s ≤ C w(γ)`

for γ in rational N\GL, where w is a permutation of the fixed majorant,
uniform in g. Here Q is GL quotient height. On compact sets we can take
a fixed permutation with a compact-dependent constant.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL.TW

open GroupTheory.Langlands

section
variable (F : Type) [Field F] [NumberField F]

/-- inputs on GL heights and decomposition -/
class Geometry : Prop where
  height_mul {n} (g h : MGL n (Adele F)) : height (g*h) ≤ height g * height h
  height_cont {n : ℕ} : Continuous (height (F := F) (n := n))
  det_rat {n} (γ : MGL n F) : detNorm (rat γ) = 1
  summable (n : ℕ) : ∃ A : ℕ, Summable (fun γ : MGL n F => (height (rat γ) ^ A)⁻¹)
  decomp {n} (g : MGL n (Adele F)) :
    ∃ (u : unip n (Adele F)) (a : Fin n → Idele F) (k : adelK n F), g = u.val * (diag a * k.val)

end

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "Γ" => (MGL n F ⧸ unip n F)
local notation "Ψ" => AddCharacter (Adele F)

def DiagonalBound (f : G → ℂ) (e : ℕ) (s C : ℝ) : Prop :=
  ∀ a (k : adelK n F),
    ‖f (diag a * k.val)‖ * diagWeightGlobal a ^ e * detNorm (diag a) ^ s ≤ C

def PullBound (f : G → ℂ) (e : ℕ) (s C : ℝ) : Prop :=
  ∀ g, ∃ u : unip n F,
    ‖f g‖ * height (rat u.val * g) ^ e * detNorm g ^ s ≤ C

theorem pull [Geometry F] [HaveUnipotentDHaar F]
    (ψ : Ψ) (e : ℕ) (s C : ℝ) (hc : 0 < C) :
    ∃ B, 0 < B ∧ ∀ f : G → ℂ,
      ψ.IsWhittaker f → DiagonalBound f e s C → PullBound f e s B := by
  obtain ⟨K,hK,hr⟩ := ((Blocks.ones n).isPeriod_unipotent F).reps
  obtain ⟨B,hB⟩ := (hK.image (Geometry.height_cont.comp continuous_subtype_val)).bddAbove
  let D := max B 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right ..)
  refine ⟨C * D^e, by positivity, fun f hf h g => ?_⟩
  obtain ⟨u,a,k,rfl⟩ := Geometry.decomp g
  obtain ⟨_,⟨γ,rfl⟩,hγ⟩ := hr u
  refine ⟨γ, ?_⟩
  have hu : height (rat γ.val * u.val) ≤ D :=
    (hB (Set.mem_image_of_mem _ hγ)).trans (le_max_left ..)
  have hk : height (diag a * k.val) ≤ diagWeightGlobal a := by
    refine (Geometry.height_mul ..).trans ?_
    rw [height_of_mem_adelK k.property, mul_one]
    exact height_le a
  have hh := (Geometry.height_mul ..).trans (mul_le_mul hu hk (height_pos _).le hD.le)
  have hδ : detNorm u.val = 1 := by
    change uvol (det u.val) = 1
    rw [det_of_mem_unip u.property,map_one]
  rw [hf.norm u, map_mul, map_mul, hδ, detNorm_of_mem_adelK k.property, one_mul,
    mul_one, ← mul_assoc (rat γ.val)]
  have hd := Real.rpow_nonneg (detNorm_pos (diag a)).le s
  calc
    _ ≤ ‖f (diag a * k.val)‖ * (D * diagWeightGlobal a)^e * detNorm (diag a)^s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (height_pos _).le hh _) (norm_nonneg _)) hd
    _ = ‖f (diag a * k.val)‖ * diagWeightGlobal a ^ e * detNorm (diag a)^s * D^e := by
      rw [mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (h _ _) (by positivity)

structure Majorant (w : Γ → ℝ) (A : ℕ) : Prop where
  summable : Summable w
  bound (a : MGL n F) : (height (rat a) ^ A)⁻¹ ≤ w (leftMk _ a)

theorem Majorant.exists [Geometry F] : ∃ (A : ℕ) (w : Γ → ℝ), Majorant w A := by
  obtain ⟨A,hA⟩ := Geometry.summable (F := F) n
  refine ⟨A,_,(hA.hasSum.tsum_fiberwise (leftMk _)).summable,fun a => ?_⟩
  exact (hA.subtype (· ∈ leftMk (unip n F) ⁻¹' {leftMk _ a})).le_tsum
    ⟨a,rfl⟩ (fun _ _ => inv_nonneg.mpr (pow_nonneg (height_pos _).le _))

section

variable {w : (MGL n F ⧸ unip n F) → ℝ} {A d : ℕ} {s C : ℝ}
variable {f : MGL n (Adele F) → ℂ}

theorem Majorant.nonneg (h : Majorant w A) (γ) : 0 ≤ w γ := by
  obtain ⟨a,rfl⟩ := leftMk_surjective _ γ
  exact (inv_nonneg.mpr (pow_nonneg (height_pos _).le _)).trans (h.bound a)

/-- Scalar inequalities used after comparing heights. -/
theorem mass_alg {T δ H H₀ Q B z W : ℝ}
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (hQ : 0 ≤ Q) (hle : Q ≤ H)
    (hB : 0 ≤ B) (hle' : H₀ ≤ B * Q) (hz : 0 < z) (hz' : z ≤ H * H₀)
    (hc : 0 ≤ C) (h : T * H^(d + 2*A) * δ ≤ C) (hw : (z^A)⁻¹ ≤ W) :
    Q^d * T * δ ≤ C * B^A * W := by
  have hH := hQ.trans hle
  have hz'' : z ≤ B * H^2 := calc
    _ ≤ H * (B * H) := hz'.trans (mul_le_mul_of_nonneg_left
      (hle'.trans (mul_le_mul_of_nonneg_left hle hB)) hH)
    _ = _ := by ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (mul_nonneg hc (by positivity)))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ H^d * T * δ * (B * H^2)^A := by gcongr
    _ = (T * H^(d + 2*A) * δ) * B^A := by rw [pow_add,pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

variable [Geometry F]

theorem Majorant.term (h : Majorant w A) (hc : 0 ≤ C) (hf : PullBound f (d+2*A) s C)
    (g : G) (a : MGL n F) {B : ℝ} (hB : 0 ≤ B) (ha : height (rat a * g) ≤ B * qheight g)
    (γ : Γ) :
    qheight g ^ d * ‖f (rat (leftOut γ) * g)‖ * detNorm g ^ s ≤
      C * B^A * w (a • γ) := by
  obtain ⟨u,hu⟩ := hf (rat (leftOut γ) * g)
  rw [← mul_assoc (rat u.val), ← map_mul, map_mul detNorm,
    Geometry.det_rat,one_mul] at hu
  let b := u.val * leftOut γ
  have hγ : leftMk (unip n F) b = γ :=
    (leftMk_eq_iff.mpr ⟨u,rfl⟩).trans (leftMk_leftOut γ)
  have hz : height (rat (b*a⁻¹)) ≤ height (rat b * g) * height (rat a * g) := by
    have e : rat b * g * (rat a * g)⁻¹ = rat (b*a⁻¹) := by simp [mul_assoc]
    have ht := Geometry.height_mul (rat b * g) (rat a * g)⁻¹
    rwa [height_inv,e] at ht
  have hw := h.bound (b*a⁻¹)
  rw [leftMk_mul_right,inv_inv,hγ] at hw
  exact mass_alg (norm_nonneg _) (Real.rpow_nonneg (detNorm_pos _).le _)
    (qheight_pos _).le (qheight_le g b) hB ha (height_pos _) hz hc hu hw

theorem Majorant.compact (h : Majorant w A) (hc : 0 ≤ C) (hf : PullBound f (d+2*A) s C) :
    NCompactBound f := by
  intro S hS
  obtain ⟨b,hb⟩ := (hS.image Geometry.height_cont).bddAbove
  let B := max b 0
  have hB : 0 ≤ B := le_max_right ..
  have hδ : Continuous (fun g : G => (detNorm g ^ s)⁻¹) :=
    (continuous_detNorm.rpow_const (fun g => Or.inl (detNorm_pos g).ne')).inv₀
      (fun g => (Real.rpow_pos_of_pos (detNorm_pos g) _).ne')
  obtain ⟨D,hD⟩ := (hS.image hδ).bddAbove
  refine ⟨_,(h.summable.mul_left (C*B^A)).mul_right D,fun γ g hg => ?_⟩
  have ha : height (rat (1 : MGL n F) * g) ≤ B * qheight g := by
    rw [map_one, one_mul]
    exact (hb (Set.mem_image_of_mem _ hg)).trans
      ((le_max_left ..).trans (le_mul_of_one_le_right hB (one_le_qheight g)))
  have ht := h.term hc hf g 1 hB ha γ
  rw [one_smul] at ht
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_qheight _))).trans <|
    ((le_mul_inv_iff₀ (Real.rpow_pos_of_pos (detNorm_pos g) _)).mpr ht).trans
      (mul_le_mul_of_nonneg_left (hD (Set.mem_image_of_mem _ hg))
        (mul_nonneg (mul_nonneg hc (pow_nonneg hB _)) (h.nonneg _)))

theorem Majorant.globalBound (h : Majorant w A) (hc : 0 ≤ C)
    (hf : PullBound f (d+2*A) s C) (g) :
    qheight g ^ d * nSeriesAbs f g * detNorm g ^ s ≤ C * 2^A * ∑' γ, w γ := by
  have hg : qheight g < 2 * qheight g := lt_mul_of_one_lt_left (qheight_pos _) (by norm_num)
  obtain ⟨a,ha⟩ := exists_lt_of_ciInf_lt hg
  rw [nSeriesAbs, ← tsum_mul_left, ← tsum_mul_right,
    ← (MulAction.toPerm a).tsum_eq w, ← tsum_mul_left]
  apply Summable.tsum_le_tsum (h.term hc hf g a (by norm_num) ha.le)
  · exact ((((h.compact hc hf).summable g).norm).mul_left _).mul_right _
  · exact (h.summable.comp_injective (MulAction.toPerm a).injective).mul_left _

end

theorem criterion [Geometry F] [HaveUnipotentDHaar F] (ψ : Ψ) (d : ℕ) :
    ∃ e : ℕ, ∀ (s C : ℝ), 0 < C →
      ∃ B, 0 < B ∧ ∀ f : G → ℂ,
        ψ.IsWhittaker f → DiagonalBound f e s C →
        NCompactBound f ∧ ∀ g, qheight g ^ d * nSeriesAbs f g * detNorm g ^ s ≤ B := by
  obtain ⟨A,w,h⟩ := Majorant.exists (n := n) (F := F)
  refine ⟨d+2*A,fun s C hc => ?_⟩
  obtain ⟨D,hD,hp⟩ := pull (n := n) ψ (d+2*A) s C hc
  refine ⟨max 1 (D * 2^A * ∑' γ, w γ),
    zero_lt_one.trans_le (le_max_left ..),fun f hw hf => ?_⟩
  exact ⟨h.compact hD.le (hp f hw hf),fun g =>
    (h.globalBound hD.le (hp f hw hf) g).trans (le_max_right ..)⟩

end OAI.NumberTheory.Langlands.MGL.TW
