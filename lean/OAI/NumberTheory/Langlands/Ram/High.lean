module

public import OAI.NumberTheory.Langlands.Ram.HeightIntegral
public import OAI.NumberTheory.Langlands.LocalDifferent
import OAI.NumberTheory.Langlands.Ram.ContactSum
import OAI.NumberTheory.Langlands.UnramPart

/-!
# The final affine piece and different

`Ended K L r` means the ramification action above r is trivial.
It's equivalent to reaching the final affine minorant of ψ,
whose intercept is minus the wild part of the different exponent.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

/-- Last upper break ≤ r. -/
@[expose] def Ended (r : ℝ) : Prop := ∀ s, r < s → upperSize K L s = 1

variable {K L} in
lemma Ended.mono {r s : ℝ} (h : Ended K L r) (hrs : r ≤ s) : Ended K L s :=
  fun t ht ↦ h t (hrs.trans_lt ht)

variable [Algebra K L] [NormSMulClass K L]

private lemma clip_eventually (d : WithTop ℝ) (hd : d ≠ ⊤) :
    ∀ᶠ r in atTop, clip (height K L (r+1)) d = d.untopD 0 := by
  cases d with
  | top => contradiction
  | coe d =>
    have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
    filter_upwards [eventually_ge_atTop (d * ramIndex K L)] with r hr
    rw [height_add_one]
    exact min_eq_right ((le_div_iff₀ he).mpr
      ((hr.trans (id_le_psi K L r)).trans (le_add_of_nonneg_right zero_le_one)))

theorem psi_eventually :
    ∀ᶠ r in atTop, psi K L r = ramIndex K L * r - traceLoss K L := by
  classical
  have := LocalFld.finiteDimensional K L
  let f : L →ₐ[K] AlgClosure K := IsAlgClosed.lift
  have h (g : L →ₐ[K] AlgClosure K) : ∀ᶠ r in atTop,
      clip (height K L (r+1)) (pair K f g) =
        (if f = g then height K L (r+1) else 0) + (pair K f g).untopD 0 := by
    by_cases hfg : f = g
    · subst g
      simp
    · simp only [ite_eq_right hfg, zero_add]
      exact clip_eventually K L _ (by rwa [Ne,pair_eq_top_iff])
  filter_upwards [eventually_all.mpr h, eventually_ge_atTop 0] with r hr h0
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have hd : (diffExp K L : ℝ) + 1 = traceLoss K L + (ramIndex K L : ℝ) := by
    exact_mod_cast diffExp_add_one K L
  have eq := sum_clip_height f (show 0 ≤ r+1 by linarith)
  rw [Finset.sum_congr rfl (fun g _ ↦ hr g), Finset.sum_add_distrib,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), sum_pair_emb f, height_add_one,
    ← add_div, div_eq_iff_mul_eq he.ne'] at eq
  linarith

theorem psi_ge (r : ℝ) : ramIndex K L * r - traceLoss K L ≤ psi K L r := by
  obtain ⟨s,hs,k⟩ := ((eventually_ge_atTop r).and (psi_eventually K L)).exists
  linarith [psi_sub_le K L hs]

theorem ended_iff (r : ℝ) :
    Ended K L r ↔ psi K L r = ramIndex K L * r - traceLoss K L := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  constructor
  · intro h
    obtain ⟨s,hs,k⟩ := ((eventually_ge_atTop r).and (psi_eventually K L)).exists
    have eq : (psi K L s - psi K L r) / ramIndex K L = ∫ _ in r..s, (1:ℝ) := by
      rw [← integral_inv_upperSize, intervalIntegral.integral_of_le hs,
        intervalIntegral.integral_of_le hs]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
        (fun x hx ↦ by simp [h x hx.1])
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one,
      div_eq_iff_mul_eq he.ne'] at eq
    linarith
  · intro h s hs
    have hp := psi_ge K L s
    have ht := psi_tangent K L r s
    suffices (upperSize K L s : ℝ) ≤ 1 by
      exact le_antisymm (by exact_mod_cast this) (upperSize_pos K L s)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ((psi K L).strictMono hs))
    exact ht.trans (by rw [one_mul]; linarith)

lemma ended_of_size {r : ℝ} (hr : upperSize K L r = 1) : Ended K L r :=
  fun s hs ↦ le_antisymm ((upperSize_antitone K L hs.le).trans hr.le) (upperSize_pos K L s)

theorem upperSize_high {r : ℝ} (hr : 2 * traceLoss K L < ramIndex K L * r) :
    upperSize K L r = 1 := by
  by_contra hn
  have hn' : (2 : ℝ) ≤ upperSize K L r := by
    have := upperSize_pos K L r
    exact_mod_cast (by omega : 2 ≤ upperSize K L r)
  have h := psi_ge K L r
  have hp : 0 ≤ psi K L r := by linarith
  have ht : upperSize K L r * psi K L r ≤ ramIndex K L * r := by
    simpa using psi_tangent K L 0 r
  linarith [mul_le_mul_of_nonneg_right hn' hp]

lemma ended_high {r : ℝ} (hr : 2 * traceLoss K L ≤ ramIndex K L * r) : Ended K L r := by
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  exact fun s hs ↦ upperSize_high K L (hr.trans_lt (mul_lt_mul_of_pos_left hs he))

theorem psi_high {r : ℝ} (hr : 2 * traceLoss K L ≤ ramIndex K L * r) :
    psi K L r = ramIndex K L * r - traceLoss K L :=
  (ended_iff K L r).mp (ended_high K L hr)

lemma ended_zero_iff : Ended K L 0 ↔ traceLoss K L = 0 := by
  rw [ended_iff, psi_zero, mul_zero, eq_comm]
  simp

theorem psi_tame (h : ¬ (resChar K).val ∣ ramIndex K L) {r : ℝ} (hr : 0 ≤ r) :
    psi K L r = ramIndex K L * r := by
  have hz := (traceLoss_eq_zero K L).mpr h
  rw [(ended_iff ..).mp (((ended_zero_iff K L).mpr hz).mono hr), hz]
  simp

theorem psi_unram (h : ramIndex K L = 1) (r : ℝ) : psi K L r = r := by
  have he : Ended K L r := fun s _ ↦
    le_antisymm ((upperSize_le K L s).trans h.le) (upperSize_pos K L s)
  rw [(ended_iff ..).mp he,h,traceLoss_unram _ _ h]
  simp

variable {K L}

lemma Ended.sub {r s : ℝ} (h : Ended K L r) (hrs : r ≤ s) :
    psi K L s - psi K L r = ramIndex K L * (s - r) := by
  rw [(ended_iff ..).mp h, (ended_iff ..).mp (h.mono hrs)]
  ring

lemma Ended.loss_le {r : ℝ} (h : Ended K L r) :
    (traceLoss K L : ℝ) ≤ (ramIndex K L - (1:ℝ)) * r := by
  linarith [(ended_iff ..).mp h, id_le_psi K L r]

variable (K L)

theorem exists_last {r : ℝ} (h : upperSize K L r ≠ 1) :
    ∃ b, r ≤ b ∧ upperSize K L b ≠ 1 ∧ Ended K L b := by
  let S := {s | upperSize K L s ≠ 1}
  have hs : S.Nonempty := ⟨_,h⟩
  obtain ⟨a,ha⟩ := (psi_eventually K L).exists
  have hub (t : ℝ) (ht : Ended K L t) : ∀ s ∈ S, s ≤ t :=
    fun s hS ↦ le_of_not_gt fun hst ↦ hS (ht s hst)
  have hbdd : BddAbove S := ⟨a,fun _ ↦ hub a ((ended_iff ..).mpr ha) _⟩
  let b := sSup S
  have he : Ended K L b := by
    intro s hs
    by_contra h
    exact hs.not_ge (le_csSup hbdd h)
  refine ⟨b,le_csSup hbdd h,?_,he⟩
  intro hz
  obtain ⟨t,ht,k⟩ := (eventually_mem_nhdsWithin.and (upperSize_slope K L b)).exists
  rw [hz,Nat.cast_one,(ended_iff ..).mp he] at k
  have ht' : Ended K L t := by rw [ended_iff]; linarith
  exact (show t < b from ht).not_ge (csSup_le hs (hub t ht'))

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra L M] [NormSMulClass L M]

theorem ended_tower (r : ℝ) : Ended K M r ↔ Ended K L r ∧ Ended L M (psi K L r) := by
  simp_rw [Ended, ← upperSize_mul K L M, mul_eq_one]
  constructor
  · intro h
    refine ⟨fun s hs ↦ (h s hs).1,fun s hs ↦ ?_⟩
    obtain ⟨s,rfl⟩ := (psi K L).surjective s
    exact (h s ((psi K L).lt_iff_lt.mp hs)).2
  · exact fun h s hs ↦ ⟨h.1 s hs,h.2 _ ((psi K L).strictMono hs)⟩

end OAI.NumberTheory.Langlands.Ram
