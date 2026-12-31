module

public import OAI.NumberTheory.Langlands.LatticeModifications.Agrees
public import OAI.NumberTheory.Langlands.LatticeModifications.SizeStable
public import OAI.NumberTheory.Langlands.LatticeModifications.Neumann

/-!
# Small left changes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gauge

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n : ℕ} {E : Type} {d d' r : ℝ}

section

variable {R : Type} [NormedCommRing R] {x y z x' y' : Gauge n E R}

/-- Integral left change, through some depth. -/
structure Beat (x y : Gauge n E R) (d : ℝ) : Prop where
  pole : Pole (y*x⁻¹) 0
  small : Agrees 1 (y*x⁻¹) d

lemma Beat.symm (h : x.Beat y d) : y.Beat x d :=
  ⟨by simpa using h.pole.inv, by simpa using h.small.inv⟩

lemma Beat.mono (h : x.Beat y d) (le : d' ≤ d) : x.Beat y d' := ⟨h.pole,h.small.mono le⟩

lemma Beat.mul_right (h : x.Beat y d) (z) : Beat (x*z) (y*z) d :=
  ⟨by simpa [← mul_assoc] using h.pole, by simpa [← mul_assoc] using h.small⟩

variable {T : Type} [NormedCommRing T] (f : R →+* T)

lemma Beat.map (hf : ∀ z, ‖f z‖ ≤ ‖z‖) (h : x.Beat y d) :
    Beat (Gauge.map f x) (Gauge.map f y) d :=
  ⟨by simpa using h.pole.map f hf, by simpa using h.small.map f hf⟩

lemma beat_map_iff (hf : ∀ z, ‖f z‖ = ‖z‖) :
    Beat (map f x) (map f y) d ↔ x.Beat y d :=
  ⟨fun h => ⟨(pole_map_isometry f hf ..).mp (by rw [map_mul,map_inv]; exact h.pole),
    (agrees_map_isometry f hf).mp (by rw [map_one,map_mul,map_inv]; exact h.small)⟩,
    Beat.map f (fun _ => (hf _).le)⟩

variable [IsUltrametricDist R]

lemma Beat.bound (h : x.Beat y d) (hx : x.Pole r) : y.Pole r := by
  simpa using h.pole.mul hx

lemma Beat.agrees (h : x.Beat y d) (hx : x.Pole r) : x.Agrees y (d-r) := by
  simpa using h.small.mul_right hx

variable [NormOneClass R]

omit [IsUltrametricDist R] in
lemma Beat.refl (x : Gauge n E R) (d : ℝ) : x.Beat x d :=
  ⟨by simpa using Pole.one, by simpa using Agrees.refl _ _⟩

lemma beat_of_small (hd : 0 ≤ d) (h : Agrees 1 (y*x⁻¹) d) : x.Beat y d :=
  ⟨h.pole Pole.one (neg_nonpos.mpr hd),h⟩

lemma Agrees.beat (h : x.Agrees y d') (hx : x.Pole r) (hd : 0 ≤ d) (le : d+r ≤ d') :
    x.Beat y d := by
  refine beat_of_small hd ?_
  simpa using (h.mul_right hx.inv).mono (by linarith : d ≤ _)

lemma Beat.trans (h : x.Beat y d) (k : y.Beat z d) : x.Beat z d :=
  ⟨by simpa using k.pole.mul h.pole,
   by simpa using k.small.mul h.small .one h.pole (by simp) (by simp) (δ := d)⟩

lemma Beat.mul_left (h : x.Beat y d') (hz : z.Pole r)
    (hd : 0 ≤ d) (le : d + 2*r ≤ d') :
    Beat (z*x) (z*y) d := by
  apply beat_of_small hd
  simpa [← mul_assoc] using ((h.small.mul_left hz).mul_right hz.inv).mono
    (by linarith : d ≤ _)

lemma Beat.mul (hx : x.Beat x' d) (hy : y.Beat y' d') (px : x.Pole r)
    (hd : 0 ≤ d) (le : d + 2*r ≤ d') : Beat (x*y) (x'*y') d :=
  (hy.mul_left px hd le).trans (hx.mul_right _)

lemma Beat.cancel_left (hx : x.Beat x' d') (h : Beat (x*y) (x'*y') d')
    (px : x.Pole r) (hd : 0 ≤ d) (le : d + 2*r ≤ d') : y.Beat y' d := by
  simpa using (h.trans (hx.symm.mul_right _)).mul_left px.inv hd le

lemma beat_of_matrix [CompleteSpace R] (hd : 0 < d) (hx : x.Pole r)
    (h : MatFamily.Pole (matrix x - matrix y) (-(d+r))) : x.Beat y d := by
  have h' : MatFamily.Pole (matrix 1 - matrix (y*x⁻¹)) (-d) := by
    rw [map_mul,map_one,← matrix_mul_matrix_inv x,← sub_mul]
    exact (h.mul hx.2).mono (by linarith)
  obtain ⟨z,hz,e⟩ := Pole.one.perturb le_rfl hd h'
  rw [matrix_injective e] at hz
  exact beat_of_small hd.le (by simpa using hz)

end

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

lemma beat_ofWB (x y : Gauge n E (WB p K)) :
    Beat (map MF.ofWB x) (map MF.ofWB y) d ↔ x.Beat y d :=
  beat_map_iff _ MF.norm_ofWB

lemma beat_frame {x y : Gauge n E (MF p K)} :
    Beat x y d ↔ ∃ g, map MF.of g * x = y ∧ Congr (Tags.depth p K d) 1 g := by
  constructor
  · intro h
    obtain ⟨g,hg⟩ := (mf_pole_zero_iff _).mp h.pole
    exact ⟨g,by rw [hg,inv_mul_cancel_right],
      (congr_depth_iff_mer ..).mpr (by rw [map_one,hg]; exact h.small)⟩
  · rintro ⟨g,rfl,hg⟩
    rw [congr_depth_iff_mer,map_one] at hg
    exact ⟨by rw [mul_inv_cancel_right]; exact pole_mf_of _,by simpa using hg⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gauge
