module

public import OAI.NumberTheory.Langlands.PNT.Sharp

/-! Regrouping sums over primes, with compatible sizes. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.PNT
open Finset

variable {ι κ E : Type}

/-- `v` is obtained by grouping `w`, preserving sizes. -/
def Grouping [AddCommMonoid E] (S : Size ι) (T : Size κ) (w : ι → E) (v : κ → E) : Prop :=
  ∃ (p : ι → κ) (fiber : κ → Finset ι),
    (∀ i, S.q i = T.q (p i)) ∧ (∀ i j, i ∈ fiber j ↔ p i = j) ∧ (∀ j, ∑ i ∈ fiber j, w i = v j)

variable {S : Size ι} {T : Size κ} {w : ι → E} {v : κ → E}

namespace Grouping

lemma equiv [AddCommMonoid E] (e : ι ≃ κ) (h : ∀ i, S.q i = T.q (e i))
    (he : ∀ i, w i = v (e i)) : Grouping S T w v := by
  classical
  exact ⟨e, fun j => {e.symm j}, h, by simp [e.eq_symm_apply], by simp [he]⟩

section
variable [AddCommMonoid E] [Module ℝ E]

lemma window (h : Grouping S T w v) (s : Set ℝ) (f : ℕ → ℝ) :
    ∑ i ∈ S.window s, f (S.q i) • w i = ∑ j ∈ T.window s, f (T.q j) • v j := by
  classical
  obtain ⟨p, F, hq, hF, hv⟩ := h
  have hw (i) : i ∈ S.window s ↔ p i ∈ T.window s := by
    by_cases hs : BddAbove s <;> simp [Size.window, hs, Size.L, hq]
  rw [← sum_fiberwise_of_maps_to (fun i => (hw i).mp)]
  refine sum_congr rfl fun j hj => ?_
  have he : {i ∈ S.window s | p i = j} = F j := by
    ext i
    simp only [mem_filter, hw, hF]
    exact and_iff_right_of_imp (fun he => he.symm ▸ hj)
  rw [he, ← hv, smul_sum]
  exact sum_congr rfl fun i hi => by rw [hq, (hF _ _).mp hi]

lemma total (h : Grouping S T w v) (s : Set ℝ) : S.total w s = T.total v s :=
  h.window s (fun q => Real.log q)

lemma mass (h : Grouping S T w v) (s : Set ℝ) : S.mass w s = T.mass v s :=
  h.window s (fun q => Real.log q / q)

lemma theta (h : Grouping S T w v) (X : ℝ) : S.theta w X = T.theta v X := by
  rcases le_or_gt X 0 with hX | hX
  · have hempty {α : Type} (S : Size α) : S.through X = ∅ := by
      ext i
      simpa using (hX.trans_lt (S.pos i)).not_ge
    simp [Size.theta, hempty]
  rw [← Real.exp_log hX, ← Size.total_Iic, ← Size.total_Iic, h.total]
end

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {r : Rate} {d : E} {C : ℝ}

lemma law (h : Grouping S T w v) :
    HasPrimeLaw r S w d ↔ HasPrimeLaw r T v d := by simp only [HasPrimeLaw, h.theta]

lemma sharp (h : Grouping S T w v) : Sharp S w d C ↔ Sharp T v d C := by
  simp only [Sharp, h.theta]

end OAI.NumberTheory.Langlands.PNT.Grouping
