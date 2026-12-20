module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Cubic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet
open North Gal
open scoped Matrix ComplexConjugate

private def plume : ℤ_[trio] →+* ℂ :=
  (beam trio).symm.toRingEquiv.toRingHom.comp (algebraMap ..)

@[no_expose] def gem : ℂ := plume jaw

lemma gem_sq : gem^2 = -2 := by rw [gem,← map_pow,jaw_sq,map_neg,map_ofNat]

lemma gem_bar : conj gem = -gem := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (conj gem)^2 = gem^2 by
    rw [← map_pow,gem_sq,map_neg,map_ofNat]) with h|h
  · have e : (Complex.normSq gem : ℂ) = -2 := by
      rw [← Complex.mul_conj,h,← pow_two,gem_sq]
    have : Complex.normSq gem = -2 := Complex.ofReal_injective (by simpa using e)
    linarith [Complex.normSq_nonneg gem]
  exact h

private def coat : (Mat ℂ)ˣ := ⟨!![2,gem-1; 0,1], !![1/2,(1-gem)/2; 0,1],
  by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; ring_nf,
  by rw [Matrix.mul_fin_two,Matrix.one_fin_two]; ring_nf⟩

@[no_expose] def silk : G →* Mat ℂ where
  toFun g := coat.val * plume.mapMatrix (satin g) * coat⁻¹.val
  map_one' := by simp
  map_mul' x y := by rw [map_mul,map_mul]; simp [mul_assoc]

private lemma silk_eq (g) :
    silk g = coat.val * plume.mapMatrix (satin g) * coat⁻¹.val := rfl

lemma silk_det (g) : (silk g).det = ω g.val.det := by
  rw [silk_eq,Matrix.det_units_conj,← RingHom.map_det,satin_det,map_intCast,ω_apply]

def θ (g) := (silk g).trace

private lemma read_satin (g) : θ g = plume (satin g).trace := by
  rw [θ,silk_eq,Matrix.trace_units_conj,map_mat_trace]

lemma satin_agrees (g) : beam trio (θ g) = algebraMap _ _ (satin g).trace := by
  rw [read_satin]
  exact (beam trio).apply_symm_apply _

lemma silk_inj : Function.Injective silk := by
  have inj : Function.Injective plume :=
    (beam trio).symm.injective.comp (show Function.Injective (algebraMap ℤ_[trio] (QL trio)) from by
      rw [IsScalarTower.algebraMap_eq _ ℚ_[trio] _]
      exact (algebraMap ℚ_[trio] (QL trio)).injective.comp Subtype.val_injective)
  intro x y e
  rw [silk_eq,silk_eq,Units.mul_left_inj,Units.mul_right_inj] at e
  exact satin_inj (Matrix.ext (fun i j ↦ inj (congrArg (fun a : Mat ℂ ↦ a i j) e)))

private lemma silk_u :
    silk u = !![(gem-1)/2,-(1/2); 1/2,(-gem-1)/2] := by
  rw [silk_eq,satin_u,map_small,map_zero,map_neg,map_one]
  unfold coat
  rw [Units.inv_mk]
  dsimp only
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
  ring_nf; rw [gem_sq]; ring_nf

private lemma silk_j : silk j = !![-1,0; 0,1] := by
  rw [silk_eq,satin_j,map_small,map_zero,map_neg,map_sub,map_one,
    show plume jaw = gem from rfl]
  unfold coat
  rw [Units.inv_mk]
  dsimp only
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]; ring_nf

lemma silk_unitary (g) : silk g * (silk g)ᴴ = 1 := by
  have star (a b c d : ℂ) :
      (!![a,b; c,d])ᴴ = !![conj a,conj c; conj b,conj d] := by
    ext i j : 1; fin_cases i <;> fin_cases j <;> rfl
  induction g using walk with
  | one => simp
  | mul x y hx hy =>
    rw [map_mul,Matrix.conjTranspose_mul,← mul_assoc,mul_assoc (silk x),hy,mul_one,hx]
  | U =>
    rw [silk_u,star]
    simp only [map_sub,map_neg,map_div₀,map_ofNat,map_one,gem_bar]
    rw [Matrix.mul_fin_two,Matrix.one_fin_two]
    ring_nf; rw [gem_sq]; ring_nf
  | J =>
    rw [silk_j,star,Matrix.mul_fin_two,Matrix.one_fin_two]
    simp

lemma θ_one : θ 1 = 2 := by simp [θ]
lemma θ_z (g) : θ (z*g) = -θ g := by
  rw [read_satin,map_mul,satin_z,neg_one_mul,Matrix.trace_neg,map_neg,read_satin]
lemma θ_u : θ u = -1 := by simp [read_satin,satin_u,Matrix.trace_fin_two]
lemma θ_t : θ t = -gem := by simp [read_satin,satin_t,Matrix.trace_fin_two,gem]
lemma θ_t2 : θ (t^2) = 0 := by simp [read_satin,satin_t2,Matrix.trace_fin_two]
lemma θ_j : θ j = 0 := by simp [θ,silk_j,Matrix.trace_fin_two]

lemma θ_class (h g) : θ (h * g * h⁻¹) = θ g := by
  rw [θ,map_mul,Matrix.trace_mul_comm,← map_mul,inv_mul_cancel_left]
  rfl
