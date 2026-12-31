module

public import OAI.NumberTheory.Langlands.Ram.Herbrand
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Ram.Relative
import OAI.NumberTheory.Langlands.IndexTower

/-!
# Upper size and slope of Herbrand functions

For a Galois extension this will be the order of the upper group.
Generally this counts embeddings meeting the upper threshold.
It can be defined without specifying the embedding of the base,
since exactly recovered by the left slope.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Filter
open scoped Topology

variable (K L : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

private def HasSize (r : ℝ) (n : ℕ) : Prop :=
  ∀ᶠ s in 𝓝[<] r, n * (psi K L r - psi K L s) = ramIndex K L * (r - s)

/-- Upper orbit size (ramification parameter). -/
def upperSize (r : ℝ) : ℕ := Classical.epsilon (HasSize K L r)

private lemma hasSize_unique {r : ℝ} {m n : ℕ}
    (hm : HasSize K L r m) (hn : HasSize K L r n) : m = n := by
  obtain ⟨s,hs,a,b⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ _ in 𝓝[<] r, _ from hm).and hn)).exists
  have : 0 < psi K L r - psi K L s := sub_pos.mpr ((psi K L).strictMono hs)
  exact_mod_cast mul_right_cancel₀ this.ne' (a.trans b.symm)

private lemma upperSize_of {r : ℝ} {n : ℕ} (h : HasSize K L r n) :
    upperSize K L r = n :=
  hasSize_unique _ _ (Classical.epsilon_spec (p := HasSize K L r) ⟨_,h⟩) h

private lemma hasSize_nonpos {r : ℝ} (hr : r ≤ 0) : HasSize K L r (ramIndex K L) := by
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [psi_of_nonpos K L hr, psi_of_nonpos K L ((show s < r from hs).le.trans hr)]

lemma upperSize_of_nonpos {r : ℝ} (hr : r ≤ 0) : upperSize K L r = ramIndex K L :=
  upperSize_of K L (hasSize_nonpos _ _ hr)

@[simp] lemma upperSize_zero : upperSize K L 0 = ramIndex K L :=
  upperSize_of_nonpos K L le_rfl

lemma height_add_one (r : ℝ) :
    height K L (r + 1) = (psi K L r + 1) / ramIndex K L := by
  rw [height, add_sub_cancel_right]

lemma continuous_height : Continuous (height K L) :=
  (((psi K L).continuous.comp (continuous_id.sub continuous_const)).add
    continuous_const).div_const _

variable [Algebra K L] [NormSMulClass K L]

private lemma clip_left (r : ℝ) (d : WithTop ℝ) :
    ∀ᶠ s in 𝓝[<] r, clip (height K L (r+1)) d - clip (height K L (s+1)) d =
      if ↑(height K L (r+1)) ≤ d then height K L (r+1) - height K L (s+1) else 0 := by
  cases d with
  | top => simp
  | coe d =>
    simp only [clip_coe,WithTop.coe_le_coe]
    rcases le_or_gt (height K L (r+1)) d with h|h
    · filter_upwards [eventually_mem_nhdsWithin] with s hs
      rw [ite_eq_left h,min_eq_left h,min_eq_left]
      exact ((height_strictMono K L) (by simpa using (show s < r from hs))).le.trans h
    have hc : Continuous (fun s ↦ height K L (s+1)) :=
      (continuous_height K L).comp (continuous_id.add continuous_const)
    filter_upwards [(hc.continuousWithinAt.eventually (eventually_gt_nhds h))] with s hs
    rw [ite_eq_right h.not_ge,min_eq_right h.le,min_eq_right hs.le,sub_self]

section

variable {K L} {M : Type} [NormedField M] [IsUltrametricDist M]
  [Algebra K M] [NormSMulClass K M] [IsAlgClosed M]
  (f : L →ₐ[K] M)

theorem sum_clip_height [FiniteDimensional K L] {c : ℝ} (hc : 0 ≤ c) :
    ∑ g : L →ₐ[K] M, clip (height K L c) (pair K f g) = c := by
  have h : -1 ≤ psi K L (c-1) := by
    rw [← psi_of_nonpos K L (show (-1 : ℝ) ≤ 0 by norm_num)]
    exact (psi K L).monotone (by linarith)
  rw [height, ← relative_sum f h, ← phi_relative, phi_psi, sub_add_cancel]

private lemma hasSize_card {r : ℝ} (hr : -1 < r) :
    HasSize K L r (Nat.card {g : L →ₐ[K] M // ↑(height K L (r+1)) ≤ pair K f g}) := by
  have := LocalFld.finiteDimensional K L
  let h (t : ℝ) := height K L (t+1)
  let P (g : L →ₐ[K] M) := ↑(h r) ≤ pair K f g
  filter_upwards [(eventually_gt_nhds hr).filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr (fun g : L →ₐ[K] M ↦ clip_left K L r (pair K f g))] with s hs k
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have eq : r - s = Nat.card {g // P g} * (h r - h s) := by
    calc
      _ = ∑ g : L →ₐ[K] M, (clip (h r) (pair K f g) - clip (h s) (pair K f g)) := by
        unfold h
        rw [Finset.sum_sub_distrib, sum_clip_height f (by linarith),
          sum_clip_height f (by linarith), add_sub_add_right_eq_sub]
      _ = ∑ g : L →ₐ[K] M, (if P g then h r - h s else 0) :=
        Finset.sum_congr rfl fun g _ ↦ k g
      _ = _ := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
          Fintype.card_subtype]
  change (Nat.card {g // P g} : ℝ) * _ = _
  rw [eq]
  unfold h
  rw [height_add_one,height_add_one, ← sub_div, add_sub_add_right_eq_sub, mul_left_comm
    (ramIndex K L : ℝ), mul_div_cancel₀ _ he.ne']

theorem upperSize_card {r : ℝ} (hr : -1 < r) :
    upperSize K L r = Nat.card {g : L →ₐ[K] M // ↑(height K L (r+1)) ≤ pair K f g} :=
  upperSize_of K L (hasSize_card f hr)

end

theorem upperSize_slope (r : ℝ) :
    ∀ᶠ s in 𝓝[<] r, upperSize K L r * (psi K L r - psi K L s) = ramIndex K L * (r - s) := by
  apply Classical.epsilon_spec (p := HasSize K L r)
  rcases le_or_gt r 0 with hr|hr
  · exact ⟨_,hasSize_nonpos K L hr⟩
  have := LocalFld.finiteDimensional K L
  exact ⟨_,hasSize_card (IsAlgClosed.lift : L →ₐ[K] AlgClosure K) (by linarith)⟩

lemma upperSize_pos (r : ℝ) : 0 < upperSize K L r := by
  obtain ⟨s,hs,k⟩ := (eventually_mem_nhdsWithin.and (upperSize_slope K L r)).exists
  have he : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  have h := mul_pos he (sub_pos.mpr (show s < r from hs))
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,zero_mul] at k
  exact h.ne k

theorem upperSize_antitone : Antitone (upperSize K L) := by
  have h {r s : ℝ} (hr : -1 < r) (hrs : r ≤ s) : upperSize K L s ≤ upperSize K L r := by
    have := LocalFld.finiteDimensional K L
    let f : L →ₐ[K] AlgClosure K := IsAlgClosed.lift
    rw [upperSize_card f (hr.trans_le hrs), upperSize_card f hr]
    apply Nat.card_mono
    · exact Set.toFinite _
    · intro g hg
      exact (WithTop.coe_le_coe.mpr ((height_strictMono K L).monotone
        (add_le_add_left hrs 1))).trans hg
  intro r s hrs
  rcases lt_or_ge (-1) r with hr|hr
  · exact h hr hrs
  rw [upperSize_of_nonpos K L (show r ≤ 0 by linarith)]
  rcases le_total s 0 with hs|hs
  · exact (upperSize_of_nonpos K L hs).le
  simpa using h (by norm_num) hs

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra L M] [NormSMulClass L M]

theorem upperSize_mul (r : ℝ) :
    upperSize K L r * upperSize L M (psi K L r) = upperSize K M r := by
  symm
  apply upperSize_of
  have ht : Tendsto (psi K L) (𝓝[<] r) (𝓝[<] psi K L r) :=
    (psi K L).continuous.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hs ↦ (psi K L).strictMono hs)
  filter_upwards [upperSize_slope K L r, ht.eventually (upperSize_slope L M _)] with s h₁ h₂
  rw [Nat.cast_mul, mul_assoc, ← psi_trans K L M r, ← psi_trans K L M s, h₂,
    mul_left_comm, h₁, ← ramIndex_mul K L M, Nat.cast_mul]
  ring

end OAI.NumberTheory.Langlands.Ram
