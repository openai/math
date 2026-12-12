module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Hermite
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.LargeBox
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.ChangeOfRings
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Lines
import OAI.NumberTheory.ABC.Transport.ExpansionMain

/-!
# Completing the central shuttle

Expand to the large box by the expansion theorem for integer masks,
perform the central translation there, then use expansion in reverse.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central

open AlgebraicTransport HorizontalPacket NumberField Filter Real OAI.LinearAlgebra OAI.NumberTheory.ABC.Decoder

/-- Bring the shuttle back to integral masks. -/
private theorem descend {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {R : Type} [CommRing R] [Algebra (𝓞 K) R]
    (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]
    {T h ℓ : ℝ} {D : ℕ}
    (ride : Shuttle K P (box R d T)
      (fun x ↦ central d (algebraMap (𝓞 K) R y) * box R d T x) h ℓ D) :
    Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) h ℓ D := by
  refine Shuttle.delocalize (R := R) u hu ?_
  have cast (x) : Unitriangular.map (algebraMap (𝓞 K) R) (box (𝓞 K) d T x) = box R d T x := by
    unfold box
    rw [← Unitriangular.map_comp, Subsingleton.elim ((algebraMap (𝓞 K) R).comp _) (Int.castRingHom R)]
  simpa only [Function.comp_def, map_mul, map_central, cast] using ride

private theorem combine {d s : ℕ} [NeZero s] [NeZero d] {P : Families d s}
    {K : Type} [Field K] {y : 𝓞 K}
    {L T h k δ H : ℝ} {D E : ℕ}
    (expand : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T) h δ D)
    (center : Shuttle K P (box (𝓞 K) d T)
      (fun x ↦ central d y * box (𝓞 K) d T x) (2 * k) (5 * δ) E)
    (cost : 2 * (h + k) ≤ H) (pos : 0 < δ) :
    Shuttle K P (box (𝓞 K) d L)
      (fun x ↦ box (𝓞 K) d L x * central d y) H (8 * δ) (D * E * D) := by
  simp_rw [← central_comm]
  exact ((expand.trans center).trans (expand.symm.leftTranslate (central d y))).mono
    (by linarith only [cost]) (by linarith only [pos])

public theorem of_hermite (interpolate : Hermite.InterpolationBound) : ShiftBound := by
  intro s r _ hs hr
  have : NeZero r := ⟨hr.ne'⟩
  obtain ⟨d, ⟨J⟩⟩ := jetIndex_exists s r
  refine ⟨d, J.le, J.shape, ?_⟩
  intro _ a B L ha ha' hdB haB hL

  -- Fix all parameters and the final cost constant.
  have hd := hs.trans J.le
  have one : (1 : ℝ) ≤ d := by exact_mod_cast (NeZero.one_le (n := d))
  have hL' : (d : ℝ)^4 ≤ L := calc
    _ ≤ (d : ℝ)^8 := by gcongr; norm_num
    _ ≤ B^8 := by gcongr
    _ ≤ _ := hL
  obtain ⟨p⟩ := Parameters.exists_parameters hr (NeZero.pos d) ha L
  obtain ⟨M, hM, budget⟩ := p.budgets one (lt_of_lt_of_le (by positivity) hL')
  refine ⟨M, hM, ?_⟩

  -- Given an encoding, choose a localization and a far scale.
  intro K _ _ y j cost hj hc enc
  have hW : 1 ≤ j + cost := hc.trans (le_add_of_nonneg_left hj)
  obtain ⟨u, R, hu, loc, ⟨C⟩⟩ := exists_code hj enc
  obtain ⟨T, hT, ⟨t, grid⟩, range, bound⟩ := budget C.positive C.D_le C.budget hW
  obtain ⟨e, path⟩ := OAI.NumberTheory.ABC.Transport.Expansion.proved hd ha ha' hdB haB hL t grid

  -- Combine for sufficiently large q.
  refine ⟨e + 2 + e, ?_⟩
  filter_upwards [path, far interpolate J p C (by omega) ha ha' hL' hT hW range]
    with q expand center
  intro P str
  obtain ⟨D, hD, step⟩ := expand P.onInt str.onInt
  obtain ⟨E, hE, middle⟩ := center P str
  refine ⟨D * E * D, ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hD hE) hD
  · have first : Shuttle K P (box (𝓞 K) d L) (box (𝓞 K) d T)
        (q * T * exp L) (slack d L) D := Shuttle.of_int K _ step
    exact combine first (descend u hu middle) (bound q) (slack_pos ..)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central
