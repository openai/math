module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Score
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Mesh.MeshLarge
import OAI.ArithmeticGeometry.Langlands.Packing
import Mathlib.RingTheory.Valuation.Integral

/-!
# Slips in the mesh case

Equal prefix lengths. The charge is controlled even when D
varies, thanks to choosing a mesh adapted to the decoder.
The field, embedding, prefix lengths and lifts are constant across
the entire band.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

open Real _root_.NumberField WeilHeightFacts

variable {p : ℕ} [Fact p.Prime]
  {D : Type} [Field D] [NumberField D]

private theorem clear [WeilHeightFacts] (R : ℝ) :
    ∃ d : ℕ, 0 < d ∧ ∀ a : D, Module.finrank ℚ D * (1 + weilHeight a) ≤ R →
      IsIntegral ℤ ((d : D) * a) := by
  let N := ⌈exp R⌉₊
  refine ⟨N.factorial, Nat.factorial_pos _, fun a ha => ?_⟩
  obtain ⟨n,hn,hn',hi⟩ := weilHeight_denom (Algebra.IsAlgebraic.isAlgebraic a)
  have hz : n ≤ N := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply hn'.trans ((exp_le_exp.mpr ?_).trans (Nat.le_ceil _))
    exact (mul_le_mul (Nat.cast_le.mpr (minpoly.natDegree_le ..))
      (le_add_of_nonneg_left zero_le_one) (weilHeight_nonneg _) (Nat.cast_nonneg _)).trans ha
  obtain ⟨m,hm⟩ := Nat.dvd_factorial hn hz
  rw [hm,mul_comm n,Nat.cast_mul,mul_assoc]
  exact (isIntegral_natCast _).mul hi

namespace Core

variable (c : Core p) {b k : ℕ}
  (σ : D →+* QpBar p) (i : c.E →+* D)

omit [NumberField D] in
private theorem bulk (S : AddSubgroup (Word c.K b)) (x : 𝓞 D) :
    ((p^b : ℕ) : 𝓞 D) * x ∈ (c.decoder σ b).skin S := by
  refine ⟨_,S.zero_mem, 0, ?_, map_zero _⟩
  rw [Near]
  change ‖σ (↑(p^b : ℕ) * x) - c.j 0‖ ≤ _
  rw [map_zero,sub_zero,map_mul,map_natCast,Nat.cast_pow,norm_mul,norm_pow,
    ← map_natCast (algebraMap ℚ_[p] (QpBar p)),norm_algebraMap'',Padic.norm_p,inv_pow]
  apply mul_le_of_le_one_right (by positivity)
  -- As Codec.mem (without local compactness).
  have h : IsIntegral (integers (QpBar p)) (σ x) :=
    x.property.map_of_comp_eq (Int.castRingHom _) σ (Subsingleton.elim ..)
  exact (Valuation.valuationSubring.integers NormedField.valuation).mem_of_integral h

omit [NumberField D] in
private theorem all_decode (hi : ∀ x, σ (i x) = c.emb x)
    (w : Word c.K b) : ∃ y : 𝓞 D, (c.decoder σ b).reads y w := by
  obtain ⟨x,e⟩ := Codec.surjective_of_dense c.i c.dense b w
  exact ⟨⟨_,x.property.map_of_comp_eq (RingHom.id ℤ) i (Subsingleton.elim ..)⟩,
    Codec.intHom c.i x, c.near_of_eq (hi _), e⟩

/-- Optimized here for #digits rather than constants.
Any prompt with a budget-R approximation costs at most 20000R. -/
theorem slip_w [WeilHeightFacts] (hi : ∀ x, σ (i x) = c.emb x)
    (R : ℝ) (le : k ≤ b) :
    ∃ x : Slip c.K b k, ∀ (u : integers c.K) (a : D),
      Module.finrank ℚ D * (1 + weilHeight a) ≤ R →
        c.Near b (σ a) u → x.cost x u ≤ 20000 * R := by
  obtain ⟨d,hd,hd'⟩ := clear (D := D) R
  choose y hy using c.all_decode (b := b) σ i hi
  obtain ⟨L,hL⟩ := Set.finite_range (fun w => house (y w : D)) |>.bddAbove
  let S := (Word.reduce (K := c.K) le).toAddMonoidHom.ker
  obtain ⟨m,hm⟩ := Mesh.exists_large hd (pow_pos (Fact.out : p.Prime).pos b)
    (c.bulk σ S) L
  obtain ⟨x,bnd,gap⟩ := m.printed («π» := (Word.reduce le).toAddMonoidHom) rfl (by
    intro u
    obtain ⟨w,e⟩ := Word.reduce_surjective le u
    exact ⟨_,_,e,hy w,(hL (Set.mem_range_self w)).trans hm⟩)
  refine ⟨x.slip, fun u a ha h => ?_⟩
  have stamp : m.pad.Stamp (fun w => Word.mk b u * w) a := by
    refine ⟨h.lifts, ?_, ⟨⟨_,hd' a ha⟩,rfl⟩⟩
    intro w hw
    change Word.reduce le w = 0 at hw
    change Word.reduce le (_ * w) = 0
    rw [map_mul, hw, mul_zero]
  apply (Pad.charge_height x stamp (show (1:ℝ) ≤ 192 by norm_num)
    (by rw [bnd,gap]; linarith only)).trans
  rw [mul_comm 4, mul_assoc]
  have est : 4 * (log (24*192) + weilHeight a) ≤ 20000 * (1 + weilHeight a) := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ) < 24*192 by norm_num), weilHeight_nonneg a]
  apply (mul_le_mul_of_nonneg_left est (Nat.cast_nonneg _)).trans
  rw [mul_left_comm]
  gcongr

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
