module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.NumberTheory.Langlands.WittVector.Unit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite approximation of Laurent gauges
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG Filter

variable {n p : ℕ} [Fact p.Prime] {E : Type}
  {K : Type} [CommRing K] [ZeroCast K p] [PerfectRing K p]

private lemma scalar (x : Laurent p K) (b : ℤ) :
    ∀ᶠ U : Finset K in atTop,
      ∀ {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
      (f : k →+* K), Function.Injective f → (U : Set K) ⊆ Set.range f →
      ∃ y, (Laurent.map f y - x).Fil b := by
  classical
  obtain ⟨a,ha⟩ := x.exists_fil
  let D := Finset.Ico a b
  refine (eventually_ge_atTop (D.image x.digit)).mono ?_
  intro U hU k _ _ _ f _ hf
  choose d hd using fun i : D => hf (hU (Finset.mem_image.mpr ⟨i,i.2,rfl⟩))
  obtain ⟨y,hy⟩ := Laurent.exists_digit (p := p) (fun i => if h : i ∈ D then d ⟨i,h⟩ else 0)
    ⟨a,fun i hi => dite_eq_right (fun h => hi.not_ge (Finset.mem_Ico.mp h).1)⟩
  refine ⟨y,Laurent.fil_sub_iff.mpr (fun i hi => ?_)⟩
  rw [Laurent.digit_map,hy]
  split
  · exact hd _
  · rename_i h
    rw [map_zero,ha i (not_le.mp fun he => h (Finset.mem_Ico.mpr ⟨he,hi⟩))]

namespace MatFamily

private lemma approx [Finite E] (x : MatFamily n E (Laurent p K)) (b : ℤ) :
    ∀ᶠ U : Finset K in atTop,
      ∀ {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
      (f : k →+* K), Function.Injective f → (U : Set K) ⊆ Set.range f →
      ∃ y, Fil (map (Laurent.map f) y - x) b := by
  filter_upwards [eventually_all.mpr fun e => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => scalar (x e i j) b] with _ h
  intro k _ _ _ f hi hf
  choose y hy using fun e i j => h e i j f hi hf
  exact ⟨fun e => Matrix.of (y e),hy⟩

/-- A matrix congruent to 1 mod p lifts to a Witt gauge. -/
lemma near_one_laurent {x : MatFamily n E (Laurent p K)} (h : Fil (x-1) 1) :
    ∃ g, Gauge.matrix (Gauge.laurent g) = x := by
  have h₀ := (h.weaken (by decide : (0:ℤ) ≤ 1)).add one_fil
  rw [sub_add_cancel] at h₀
  obtain ⟨y,rfl⟩ := fil_zero_iff.mp h₀
  rw [← map_one laurent,← map_sub] at h
  have hy : map WittVector.constantCoeff y = 1 := by
    rw [← map_one (map (WittVector.constantCoeff (p := p))),← sub_eq_zero,← map_sub]
    ext e i j
    have z := h e i j 0 (by decide)
    change (Laurent.of _).digit ↑(0:ℕ) = 0 at z
    rw [Laurent.digit_of_nat,WittVector.digit_zero_eq] at z
    exact z
  have hu (e) : IsUnit (y e) := by
    rw [Matrix.isUnit_iff_isUnit_det,WittVector.isUnit_iff_coeff_zero]
    change IsUnit (WittVector.constantCoeff _)
    rw [RingHom.map_det]
    change IsUnit (((map WittVector.constantCoeff y) e).det)
    rw [hy,Pi.one_apply, Matrix.det_one]; exact isUnit_one
  exact ⟨fun e => (hu e).unit,rfl⟩

private lemma near_prod {x y : MatFamily n E (Laurent p K)} (h : Fil (x*y-1) 1) :
    ∃ g, Gauge.matrix g = x := by
  obtain ⟨g,hg⟩ := near_one_laurent h
  have hu (e) : IsUnit (x e) := by
    have : IsUnit (x e * y e) := by
      rw [← Pi.mul_apply, ← hg]
      exact (Gauge.laurent g e).isUnit
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_mul,(Commute.all ..).isUnit_mul_iff] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this.1
  exact ⟨fun e => (hu e).unit,rfl⟩

end MatFamily

namespace Gauge

/-- Right-relative approximation. -/
lemma approx_finite [Finite E] (x : Gauge n E (Laurent p K)) (d : ℤ) :
    ∀ᶠ U : Finset K in atTop,
      ∀ {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
      (f : k →+* K), Function.Injective f → (U : Set K) ⊆ Set.range f →
      ∃ g, MatFamily.Fil (matrix (x⁻¹ * map (Laurent.map f) g) - 1) d := by
  obtain ⟨r,⟨hx,hxi⟩⟩ := x.exists_bounded
  let b := max (-r) (max 1 d + r)
  have hb : -r ≤ b := le_max_left ..
  filter_upwards [MatFamily.approx (matrix x) b,MatFamily.approx (matrix x⁻¹) b] with _ ha hi
  intro k _ _ _ f hf hu
  obtain ⟨y,hy⟩ := ha f hf hu
  obtain ⟨z,hz⟩ := hi f hf hu
  have hp : MatFamily.Fil (MatFamily.map (Laurent.map f) (y*z-1)) 1 := by
    have hy' := (hy.weaken hb).add hx
    rw [sub_add_cancel] at hy'
    have h := ((hy'.mul hz).weaken (by omega : 1 ≤ -r+b)).add
      ((hy.mul hxi).weaken (by omega))
    rw [mul_sub, sub_mul, matrix_mul_matrix_inv, sub_add_sub_cancel] at h
    rwa [map_sub,map_one,map_mul]
  obtain ⟨g,rfl⟩ := MatFamily.near_prod (x := y) (y := z)
    (fun e i j => (Laurent.fil_map_iff hf).mp (hp e i j))
  refine ⟨g,?_⟩
  have h := (hxi.mul hy).weaken (by omega : d ≤ -r+b)
  rw [mul_sub,matrix_inv_mul_matrix] at h
  rwa [map_mul,matrix_map]

end Gauge
end OAI.NumberTheory.Langlands.LatticeModifications
