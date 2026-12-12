module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Selection
public import OAI.NumberTheory.Transcendence.Schanuel.Spectrum.Norm
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Flat ThermalPrice Spectrum Places Score
open Matrix hiding vec
open scoped Classical

variable {X Y : Type}

lemma Surj.galois [Fintype Y] {A : Matrix X Y ℂ} (h : Surj A) (σ : Arch) :
    Surj (A.map σ) := by
  intro u
  obtain ⟨y, hy⟩ := h (σ.symm ∘ u)
  refine ⟨σ ∘ y, funext fun x => ?_⟩
  simpa [mulVec, dotProduct] using congrArg σ (congrFun hy x)

namespace Gen

/-- Apply a field automorphism to generator entries. -/
@[implicit_reducible] def galois (g : Gen X) (σ : Arch) : Gen X :=
  ⟨g.portLayout, g.mat.map σ, g.surj.galois σ⟩

lemma galois_mat (g : Gen X) (σ : Arch) :
    (g.galois σ).mat = g.mat.map σ := rfl

lemma galois_fixed (g : Gen X) (σ : Arch)
    (h : ∀ x j, σ (g.mat x j) = g.mat x j) : g.galois σ = g := by
  have e : g.mat.map σ = g.mat := by ext x j; exact h x j
  unfold galois
  conv_rhs => change mk g.portLayout g.mat g.surj
  congr 1

variable [Fintype X] (g : Gen X) {v : Profile} {s : g.portLayout.port → ℝ} {t : ℝ}

lemma sample_fee_upper [Nonempty X] (hs : IsScore g.portLayout.net s) (a : Sample v t)
    (side : Side) (h : ℝ) :
    ((g.galois a.σ).thaw t s).fee ⟨_, a.P, side⟩ h ≤
      (Score.fee v (g.portLayout.scene (side.hub h) X) (vec g.mat) (fun z => s z.2) -
        h * Real.log (Fintype.card X)) +
      t * (Real.log (eu (vec (g.galois a.σ).mat)) - Real.log (Fintype.card X) / 2) := by
  rw [thaw_fee]
  refine (sub_le_sub
    (thermal_upper a.friendly (g.portLayout.score_scene hs (side.hub h) X) (vec g.mat))
    le_rfl).trans ?_
  change _ + t * Real.log (eu (vec (g.galois a.σ).mat)) - _ ≤ _
  exact le_of_eq (by ring)

lemma sample_upper_eu [Nonempty X] (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) :
    ((g.galois a.σ).thaw t s).vol ⟨_, a.P, side⟩ ≤
      g.coldVolume v side s +
        t * (Real.log (eu (vec (g.galois a.σ).mat)) - Real.log (Fintype.card X) / 2) :=
  le_of_tendsto_of_tendsto' (tends_fee ..)
    ((g.tendsto_coldVolume hv hs side).add_const _) (g.sample_fee_upper hs a side)

variable [DecidableEq X]

lemma eu_sq_iso [Fintype Y] {A : Matrix X Y ℂ} (ha : A * Aᴴ = 1) :
    eu (vec A) ^ 2 = Fintype.card X := by
  have row (x) : ∑ y, ‖A x y‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq] using
      congrArg (fun M => M x x) ha
  simp [eu_sq, Fintype.sum_prod_type, ThermalPrice.vec, row]

/-- Rotate **and** rescale samples to orthonormal rows. -/
private lemma whiten [Fintype Y] (A : Matrix X Y ℂ) (σ : Arch)
    (w : LogSVD (A.map σ)) :
    ∃ B : Matrix X X ℂ, Surj B ∧ (B * A).map σ = w.right := by
  let L := keys (-w.pitch) * w.leftᴴ
  have e : L * A.map σ = w.right := by
    conv_lhs => rhs; rw [w.eq_mul]
    simp only [L, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ w.leftᴴ, w.mul_left, Matrix.mul_one, keys_neg_mul,
      Matrix.one_mul]
  have hL : Surj L := by
    intro x
    refine ⟨_, (mulVec_mulVec x L (A.map σ * w.rightᴴ)).trans ?_⟩
    rw [← Matrix.mul_assoc, e, w.right_mul, one_mulVec]
  refine ⟨_, hL.galois σ.symm, ?_⟩
  refine Eq.trans ?_ e
  ext x y
  simp [Matrix.mul_apply]

/-- After whitening, recover sample pricing by row scores and a unitary. -/
private lemma colored [Fintype Y] {A : Matrix X Y ℂ} (w : LogSVD A) (ht : t ≠ 0)
    (s : Y → ℝ) :
    (Matrix.of fun x y => (Real.exp (s y / t) : ℂ) * A x y) =
      w.left * (Matrix.of fun x y =>
        (Real.exp ((s y + t * w.pitch x) / t) : ℂ) * w.right x y) := by
  ext x y
  conv_lhs => rw [w.eq_mul, Matrix.mul_assoc]
  simp only [of_apply, Matrix.mul_apply, keys_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_div, mul_div_cancel_left₀ _ ht, Real.exp_add, Complex.ofReal_mul]
  ring

theorem sample_upper (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) :
    ((g.galois a.σ).thaw t s).vol ⟨_, a.P, side⟩ ≤
      g.coldVolume v side s + t * depth (g.galois a.σ).mat / Fintype.card X := by
  cases isEmpty_or_nonempty X
  · simp [vol_empty, coldVolume_empty]
  obtain ⟨w⟩ := LogSVD.nonempty (g.galois a.σ).surj
  obtain ⟨B,hB,e⟩ := whiten g.mat a.σ w
  let f := g.push B hB
  have ve : a.σ ∘ vec f.mat = vec w.right := congrArg vec e
  let r x := t * w.pitch x
  have endpt : f.coldVolume v side s + (∑ x, r x) / Fintype.card X =
      g.coldVolume v side s + t * depth (g.galois a.σ).mat / Fintype.card X := by
    rw [g.coldVolume_push v hs side B hB, w.depth_eq, Finset.mul_sum]
  rw [← endpt]
  refine le_of_tendsto_of_tendsto' (tends_fee ..)
    (f.tendsto_coldVolume_hub hv hs side r) fun h => ?_
  let p := side.hub h
  let L := g.portLayout.scene p X
  have hscore : IsScore L (fun z => s z.2 + r z.1) :=
    (g.portLayout.score_scene hs p X).add
      ((IsScore.atom p r).pull (Layout.local_fst _ _))
  rw [Gen.fee, face_eq]
  change Real.log (a.P.ρ L (vec (Matrix.of fun x y =>
    (Real.exp (s y / t) : ℂ) * (g.galois a.σ).mat x y)))
      - (h + t / 2) * Real.log (Fintype.card X) ≤ _
  erw [colored w a.P.tpos.ne' s]
  unfold L PortLayout.scene
  rw [a.P.iso_left w.mul_left]
  have b := thermal_upper a.friendly hscore (vec f.mat)
  rw [ve] at b
  have euLog : Real.log (eu (vec w.right)) = Real.log (Fintype.card X) / 2 := by
    rw [← eu_sq_iso w.right_mul, Real.log_pow]
    push_cast; ring
  rw [euLog] at b
  refine (sub_le_sub b le_rfl).trans (le_of_eq ?_)
  change _ + t * _ - _ = Score.fee v L (vec f.mat) (fun z => s z.2 + r z.1) - _
  ring

theorem sample_upper_fixed (hv : v.Tight) (hs : IsScore g.portLayout.net s)
    (a : Sample v t) (side : Side) (fixed : ∀ x j, a.σ (g.mat x j) = g.mat x j) :
    (g.thaw t s).vol ⟨_, a.P, side⟩ ≤
      g.coldVolume v side s + t * depth g.mat / Fintype.card X := by
  have e : g.mat.map a.σ = g.mat := by ext x j; exact fixed x j
  have t' : (g.galois a.σ).thaw t s = g.thaw t s := by
    unfold thaw galois
    dsimp
    congr 1
    ext x j; exact congrArg₂ _ rfl (fixed x j)
  have b := g.sample_upper hv hs a side
  rw [t', galois_mat, e] at b
  exact b
