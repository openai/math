module

public import OAI.NumberTheory.Langlands.LubinTower.Level
public import OAI.NumberTheory.Langlands.Ram.High
import OAI.NumberTheory.Langlands.Ram.JumpStep
import OAI.NumberTheory.Langlands.UnramPart
import OAI.NumberTheory.Langlands.IndexTower
import OAI.NumberTheory.Langlands.Ram.PairGenerator
import Mathlib.Algebra.CharP.Lemmas

/-!
# Ramification in Lubin towers

As in `../Ram/JumpBuild` for constructing new jumps, each step
past the first is single-contact; in base upper numbering
these jumps are at 1, 2, 3, ....
-/

public section

namespace OAI.NumberTheory.Langlands.LubinTower

open Ram IntermediateField

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

-- Here the constant term needn't be minus the distinguished uniformizer;
-- this private auxiliary repeats the same proof from JumpStep, to avoid
-- changing imports of many modules.
private lemma displacement {M : Type} [NormedField M] [IsUltrametricDist M]
    {p q k : ℕ} (hp : p.Prime) (hk : q = p^k)
    {x y a : M} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hxy : x ≠ y)
    (h : x^q + a*x = y^q + a*y)
    (ha : ‖(p : M)‖ ≤ ‖a‖) (ha' : 0 < ‖a‖) :
    ‖(x-y)^(q-1)‖ = ‖a‖ := by
  let X : integers M := ⟨x, hx.le⟩
  let Y : integers M := ⟨y, hy.le⟩
  obtain ⟨z, hz⟩ := exists_add_pow_prime_pow_eq hp (X-Y) Y k
  rw [sub_add_cancel, ← hk] at hz
  have hz' : x^q = (x-y)^q + y^q + p*(x-y)*y*(z:M) := by
    simpa using congrArg Subtype.val hz
  have hq : q-1+1 = q := Nat.sub_add_cancel (hk ▸ pow_pos hp.pos _)
  have eq : (x-y)^(q-1) = -(a + p*y*(z:M)) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [← pow_succ, hq]
    linear_combination h - hz'
  rw [eq, norm_neg]
  suffices h : ‖(p : M)*y*(z : M)‖ < ‖a‖ by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]
  rw [norm_mul, norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (show ‖(z:M)‖ ≤ 1 from z.prop)).trans_lt
    ((mul_le_mul_of_nonneg_right ha (norm_nonneg y)).trans_lt (mul_lt_of_lt_one_right ha' hy))

section

variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [NormedAlgebra K L]

private lemma jump_pair (hf : resDegree K L = 1) {p q k : ℕ} (hp : p.Prime) (hk : q = p^k)
    (hq : 1 < q)
    {a b : K} (ha : ‖(p : K)‖ ≤ ‖a‖) {E : ℝ} (hE : depth K a = ↑E)
    {π : L} (hπ : IsUnif π)
    (h : π ^ q + algebraMap K L a * π = algebraMap K L b)
    (f g : L →ₐ[K] AlgClosure K) (hne : f ≠ g) :
    pair K f g = ↑(E / ((q:ℝ) - 1)) := by
  have eq : pair K f g = depth K (f π - g π) :=
    pair_gen K _ _ (IntegralGen.total hf (π := ⟨π, hπ.mem_integers⟩) hπ)
  have hd : f π ≠ g π := by
    intro e
    rw [e, sub_self, depth_zero, pair_eq_top_iff] at eq
    exact hne eq
  have hs (u : L →ₐ[K] AlgClosure K) : ‖u π‖ < 1 := by
    rw [emb_norm]
    exact hπ.norm_lt_one
  have hr (u : L →ₐ[K] AlgClosure K) : (u π)^q + algebraMap K _ a * u π =
      algebraMap K _ b := by
    simpa only [map_add, map_pow, map_mul, u.commutes] using congrArg u h
  have hv : depth K ((f π - g π)^(q-1)) = ↑E := by
    rw [← hE, ← depth_algebraMap K (AlgClosure K) a, depth_eq_depth]
    apply displacement hp hk (hs f) (hs g) hd ((hr f).trans (hr g).symm)
    · rw [← map_natCast (algebraMap K (AlgClosure K)) p, norm_algebraMap', norm_algebraMap']
      exact ha
    · rw [norm_algebraMap', norm_pos_iff]
      intro e
      rw [e, depth_zero] at hE
      exact WithTop.coe_ne_top hE.symm
  have hq' : (0:ℝ) < q - 1 := sub_pos.mpr (by exact_mod_cast hq)
  rw [depth_pow, depth_of_ne_zero K (sub_ne_zero.mpr hd), ← WithTop.coe_nsmul,
    WithTop.coe_eq_coe, nsmul_eq_mul, Nat.cast_sub hq.le, Nat.cast_one] at hv
  rw [eq, depth_of_ne_zero K (sub_ne_zero.mpr hd), WithTop.coe_eq_coe,
    eq_div_iff hq'.ne', mul_comm]
  exact hv

end

variable {K} {π : Kˣ} {x : ℕ → AlgClosure K} (hx : LubinTower π x)
include hx

theorem layer_le (n : ℕ) : layer x n ≤ layer x (n+1) := by
  rw [layer, adjoin_simple_le_iff, ← hx.step (n+1)]
  have h : _ ∈ layer x (n+1) := (point x (n+1)).prop
  exact add_mem (pow_mem h _) (mul_mem (IntermediateField.algebraMap_mem ..) h)

variable (K)

structure Climbed (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    (n : ℕ) : Prop where
  end_at : Ended K L n
  psi_at : psi K L n + 1 = (resCard K : ℝ)^n
  size_at : ∀ r : ℝ, 0 < r → upperSize K L r = resCard K ^ (n+1-⌈r⌉₊)

variable {K}

omit hx in
private lemma onward
    {L M : Type}
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
    [Algebra K L] [NormSMulClass K L] [NormedAlgebra L M]
    {n : ℕ} (ih : Climbed K L n)
    (hL : ramIndex K L = size K n)
    (hM : ramIndex K M = size K (n+1))
    (fL : resDegree K L = 1) (fM : resDegree K M = 1)
    {π : K} (hπ : IsUnif π)
    {z : M} (hz : IsUnif z)
    {y : L} (hroot : z ^ resCard K + algebraMap L M (algebraMap K L π) * z = algebraMap L M y) :
    Climbed K M (n+1) := by
  have hq := one_lt_resCard K
  let := Fintype.ofFinite (resField K)
  obtain ⟨k, hp, hk⟩ := FiniteField.card (resField K) (resChar K).val
  have hq' : resCard K = (resChar K).val ^ (k : ℕ) := Nat.card_eq_fintype_card.trans hk
  have hf : resDegree L M = 1 := by simpa [fL, fM] using resDegree_mul K L M
  have he : ramIndex L M = resCard K := by
    apply mul_left_cancel₀ (ramIndex_pos K L).ne'
    rw [ramIndex_mul, hL, hM]
    simp [size, pow_succ, mul_assoc]
  let a := algebraMap K L (π : K)
  let E : ℝ := ramIndex K L
  have hE : depth L a = ↑E := by
    rw [depth_extension K, depth_algebraMap,
      (depth_eq_depth K).mpr hπ.norm_eq, depth_uniformizer]
    change _ • (↑(1:ℝ) : WithTop ℝ) = _
    rw [← WithTop.coe_nsmul, nsmul_eq_mul, mul_one]
  have ha : ‖((resChar K).val : L)‖ ≤ ‖a‖ := by
    rw [← map_natCast (algebraMap K L), norm_algebraMap'', norm_algebraMap'', hπ.norm_eq]
    exact le_uniformizer ((resChar_eq_iff K _).mp rfl)
  have hs : (n:ℝ) ≤ n.succ := by simp
  have hE' : E = ((resCard K:ℝ) - 1) * resCard K ^ n := by
    simp [E, hL, size, hq.le]
  let b := psi K L n.succ
  have hb : b + 1 = (resCard K : ℝ)^n.succ := by
    have hd : b - psi K L n = E := (ih.end_at.sub hs).trans (by simp [E])
    rw [sub_eq_iff_eq_add.mp hd, add_assoc, ih.psi_at, hE', pow_succ]
    ring
  have hb' : -1 < b := neg_one_lt_zero.trans_le ((psi_nonneg K L).mpr (by positivity))
  obtain ⟨hψ, hjump, hend⟩ := of_single_contact L M hf hb' (fun f g hne => by
    rw [jump_pair L M hf hp hq' hq ha hE hz hroot f g hne, he, hE', hb,
      pow_succ, mul_div_cancel_right₀ _ (by positivity), mul_div_cancel_left₀]
    exact sub_ne_zero.mpr (by exact_mod_cast hq.ne'))
  have hend' : Ended K M n.succ := (ended_tower K L M _).mpr ⟨ih.end_at.mono hs, hend⟩
  refine ⟨hend', ?_, fun r hr => ?_⟩
  · rw [← psi_trans K L M, hψ, hb]
  rcases le_or_gt r n.succ with hr'|hr'
  · have hj : upperSize L M (psi K L r) = ramIndex L M :=
      le_antisymm (upperSize_le ..)
        (hjump ▸ upperSize_antitone L M ((psi K L).monotone hr'))
    rw [← upperSize_mul K L M, ih.size_at r hr, hj, he, ← pow_succ]
    congr 1
    have := Nat.ceil_le.mpr hr'
    omega
  · rw [hend' r hr', Nat.sub_eq_zero_of_le (Nat.lt_ceil.mpr hr'), pow_zero]

private noncomputable abbrev inclusionNormed
    {k A : Type} [NontriviallyNormedField k]
    [NontriviallyNormedField A] [NormedAlgebra k A]
    {L M : IntermediateField k A} (hle : L ≤ M) :
    NormedAlgebra L M :=
  letI : Algebra L M := (inclusion hle).toRingHom.toAlgebra
  haveI : NormSMulClass L M := ⟨fun a b => norm_mul (algebraMap L M a) b⟩
  toNormedAlgebra L M

theorem jumps (n : ℕ) : Climbed K (layer x n) n := by
  have hq := one_lt_resCard K
  let := Fintype.ofFinite (resField K)
  obtain ⟨k, hp, hk⟩ := FiniteField.card (resField K) (resChar K).val
  have hq' : resCard K = (resChar K).val ^ (k : ℕ) := Nat.card_eq_fintype_card.trans hk
  induction n with
  | zero =>
    have he : Ended K (layer x 0) 0 := by
      rw [ended_zero_iff, traceLoss_eq_zero, hx.ram_layer, size, pow_zero, mul_one]
      intro h
      have hd : (resChar K).val ∣ resCard K := hq'.symm ▸ dvd_pow_self _ k.pos.ne'
      exact hp.not_dvd_one (show resCard K - (resCard K - 1) = 1 by omega ▸ Nat.dvd_sub hd h)
    refine ⟨by simpa using he, by simp, fun r hr => ?_⟩
    rw [he r hr, Nat.sub_eq_zero_of_le (Nat.ceil_pos.mpr hr), pow_zero]
  | succ n ih =>
    let := inclusionNormed (hx.layer_le n)
    exact onward ih (hx.ram_layer n) (hx.ram_layer _) (hx.total n) (hx.total _)
      hx.unif (hx.isUnif_point (n+1))
      (y := point x n) (Subtype.ext (hx.step _))

end OAI.NumberTheory.Langlands.LubinTower
