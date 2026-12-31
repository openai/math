module

public import OAI.NumberTheory.Langlands.Near.Clear
public import OAI.NumberTheory.Langlands.Near.Dream

/-!
# Almost dual bases lift approximate roots
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

variable {p : ℕ} [Fact p.Prime]
  {X : Type} [Nonempty X] {R : Scalars X (Cp p)}
  {H : Type} [Fintype H] [DecidableEq H] [Group H] [TopologicalSpace H]

namespace Samples

open ArithmeticGeometry.Langlands

def Almost (S : Samples R H) := ∀ v : ℝ, 1 < v → Nonempty (DualPair S.A v)

variable {S : Samples R H}

omit [TopologicalSpace H] in
private lemma reconstruct (z : Cp p) {f g : H → Column X H (Cp p)}
    (ff : ∀ i, ‖f i‖ ≤ 1) (gg : ∀ i, ‖g i‖ ≤ 1)
    (du : Dual f g (algebraMap _ _ z))
    {x : Column X H (Cp p)} (hx : ‖x‖ ≤ 1) :
    ‖(∑ i, f i ^ p * base (sumAt id (g i ^ p * x))) - z^p • x‖ ≤ err p := by
  let t (j : H) : Column X H (Cp p) := ∑ i, f i * deck j (g i)
  have eq (j : H) : t j = if j = 1 then algebraMap _ _ z else 0 := by
    ext ⟨a,h⟩
    simp [t,du.entry]
    split <;> rfl
  have hit : ∑ j, t j ^ p * deck j x = z ^ p • x := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
    · rw [eq, ite_eq_left rfl, deck_one, Algebra.smul_def, map_pow]
    · intro j _ ne
      rw [eq, ite_eq_right ne, zero_pow (Fact.out (p:=p.Prime)).ne_zero, zero_mul]
  rw [← hit]
  simp_rw [base_sum, Finset.mul_sum, map_mul, map_pow]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine NA.sum_le (err_pos p).le fun j _ => ?_
  simp_rw [← mul_assoc, ← mul_pow, ← Finset.sum_mul]
  rw [norm_sub_rev]
  exact gap_mul (dream p _ _ (fun i _ => tidy_mul (ff i) (by rw [norm_deck]; exact gg i)))
    (by rwa [norm_deck])

omit [DecidableEq H] in
private lemma approximate (x : Column X H (Cp p))
    (f : H → Column X H (Cp p)) (a b : H → Row X (Cp p))
    (fm : ∀ i, f i ∈ S.A) (ff : ∀ i, ‖f i‖ ≤ 1)
    (bm : ∀ i, b i ∈ R) (bn : ∀ i, ‖b i‖ ≤ 1)
    (bg : ∀ i, ‖a i - b i ^ p‖ ≤ err p)
    (matchup : ‖(∑ i, f i ^ p * base (a i)) - x‖ ≤ err p) :
    ∃ y ∈ S.A, ‖x-y^p‖ ≤ err p := by
  refine ⟨∑ i, f i * base (b i),
    S.A.sum_mem (fun i _ => mul_mem (fm i) (S.lift (bm i))), ?_⟩
  rw [norm_sub_rev]
  refine NA.sub_trans_le (dream p _ _ (fun i _ =>
    tidy_mul (ff i) (by rw [norm_base]; exact bn i))) ?_
  refine NA.sub_trans_le ?_ matchup
  rw [norm_sub_rev, ← Finset.sum_sub_distrib]
  refine NA.sum_le (err_pos p).le fun i _ => ?_
  rw [mul_pow]
  apply mul_gap (tidy_pow (ff i) _)
  rw [← map_pow, ← map_sub, norm_base]
  exact bg i

private lemma scaled (h : S.Almost) (roots : Roots p R (err p))
    {z : Cp p} (pos : 0 < ‖z‖) (lt : ‖z‖ < 1)
    {x} (hx : x ∈ S.A) (xn : ‖x‖ ≤ 1) :
    ∃ y ∈ S.A, ‖z^p • x - y^p‖ ≤ err p := by
  obtain ⟨d⟩ := h ‖z‖⁻¹ (by rwa [one_lt_inv₀ pos])
  let c := algebraMap (Cp p) (Row X (Cp p)) z
  let g i := base c * d.g i
  have gm (i) : g i ∈ S.A := mul_mem (S.lift (R.algebraMap_mem _)) (d.g_mem _)
  have gg (i) : ‖g i‖ ≤ 1 := by
    apply (norm_mul_le ..).trans
    rw [norm_base, show ‖c‖ = ‖z‖ from norm_algebraMap' ..]
    exact (mul_le_mul_of_nonneg_left (d.back i) pos.le).trans (mul_inv_cancel₀ pos.ne').le
  have du : Dual d.f g c := by simpa using d.dual.scale c
  let a i := sumAt id (g i ^ p * x)
  choose b bm bn bg using fun i => roots (a i)
    (S.trace (mul_mem (pow_mem (gm i) _) hx))
    ((norm_sumAt ..).trans (tidy_mul (tidy_pow (gg i) _) xn))
  exact approximate _ _ a b d.f_mem d.forward bm bn bg (reconstruct z d.forward gg du xn)

lemma Almost.roots (h : S.Almost) (roots : Roots p R (err p))
    {r : ℝ} (lo : err p < r) (hi : r ≤ 1) : Roots p S.A r := by
  obtain ⟨z,pos,lt,good⟩ := near_one p (P := fun t => err p < t^p * r)
    ((((continuous_id.pow p).mul continuous_const).tendsto _).eventually
      (lt_mem_nhds (by simpa using lo)))
  intro x hx xn
  obtain ⟨y,hy,e⟩ := scaled h roots pos lt hx xn
  let a := z⁻¹ • y
  have gap : ‖x - a^p‖ ≤ r := by
    apply (mul_le_mul_iff_right₀ (pow_pos pos p)).mp
    rw [← norm_pow, ← norm_smul, smul_sub, show a = z⁻¹ • y from rfl, smul_pow, smul_smul,
      ← mul_pow, mul_inv_cancel₀ (norm_pos_iff.mp pos), one_pow, one_smul, norm_pow]
    exact e.trans good.le
  refine ⟨a, S.A.smul_mem hy _, Row.bound_of_pow p zero_le_one ?_, gap⟩
  rw [one_pow]
  simpa using NA.sub_le xn (gap.trans hi)

end Samples
end OAI.NumberTheory.Langlands.Near
