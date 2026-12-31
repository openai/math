module

public import OAI.NumberTheory.Langlands.LatticeModifications.Speeds

/-!
# Rational approximation of native speeds for basin wells

We also put a lower floor on initial speed. Normally there is no
change, but it helps that the floor applies even for leg-free inputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Topology

variable {n : ℕ} {E Leg : Type}

/-- Rationality of a vector. -/
def AllQuot {ι : Type*} (w : ι → ℝ) : Prop :=
  ∀ i, ∃ q : ℚ, w i = q

namespace Profile

theorem weight_cases (P : Profile n E) (p : ℝ) (j : P.BoxIdx) :
    (∀ w, P.boxWeight p w j = 1) ∨ (∃ i, ∀ w, P.boxWeight p w j = w i) ∨
      (∃ i, ∀ w, P.boxWeight p w j = p * w i) := by
  cases j with
  | inr i => exact .inr (.inl ⟨.inr i,fun _ => rfl⟩)
  | inl j =>
    cases j using Fin.cases with
    | zero =>
      simp only [boxWeight_zero]
      generalize Fin.last _ = x
      cases x using Fin.cases with
      | zero => exact .inl fun _ => rfl
      | succ i => exact .inr (.inr ⟨.inl i,fun _ => rfl⟩)
    | succ i => exact .inr (.inl ⟨.inl i,fun _ => rfl⟩)

end Profile

namespace Arrangement

variable (A : Arrangement n E Leg)

def brim (p : ℕ) (r : ℚ) (w : A.clock.Panel → ℝ) : A.profile.BoxIdx → ℝ :=
  fun j => max r (A.boxSpeed p w j)

private lemma speed_cases (p : ℕ) (j : A.profile.BoxIdx) :
    (∀ w, A.boxSpeed p w j = 1) ∨ (∃ i, ∀ w, A.boxSpeed p w j = w i) ∨
      (∃ i, ∀ w, A.boxSpeed p w j = p * w i) := by
  rcases A.profile.weight_cases p j with h|⟨i,h⟩|⟨i,h⟩
  · exact .inl fun _ => h _
  · exact .inr (.inl ⟨A.panelEquiv i,fun _ => h _⟩)
  · exact .inr (.inr ⟨A.panelEquiv i,fun _ => h _⟩)

variable {w v : A.clock.Panel → ℝ} {r : ℚ}

lemma brim_out (p : ℕ) (hr : ∀ i, r ≤ w i) (j : A.profile.Panel) :
    A.brim p r w (A.profile.outIdx j) = w (A.panelEquiv j) := by
  rw [brim, boxSpeed_out]
  exact max_eq_right (hr _)

lemma speed_le_brim (p : ℕ) (r) (h : v ≤ w) :
    A.boxSpeed p v ≤ A.brim p r w := by
  intro j
  refine le_max_of_le_right ?_
  rcases A.speed_cases p j with e|⟨i,e⟩|⟨i,e⟩ <;> rw [e,e]
  · exact h _
  · exact mul_le_mul_of_nonneg_left (h _) (by positivity)

lemma continuous_brim (p r) :
    Continuous (A.brim p r) := by
  refine continuous_pi fun j => continuous_const.max ?_
  rcases A.speed_cases p j with e|⟨i,e⟩|⟨i,e⟩ <;> simp_rw [e] <;> fun_prop

lemma brim_native {p : ℕ} (hp : 0 < p) (hr : 0 < r) (h : A.clock.Native p A.order w) :
    Profile.Native p (A.brim p r w) := by
  have hspd := (A.boxSpeed_fast hp h).toNative
  refine ⟨fun j => lt_max_of_lt_right (hspd.pos j), fun j => max_le_max le_rfl (hspd.leg j), ?_⟩
  unfold brim
  rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ p)]
  exact max_le_max (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hp)) hspd.cut

lemma brim_quot (p r) (h : AllQuot w) :
    AllQuot (A.brim p r w) := by
  intro j
  unfold brim
  rcases le_total (A.boxSpeed p w j) (r : ℝ) with l|l
  · exact ⟨r,max_eq_left l⟩
  rw [max_eq_right l]
  rcases A.speed_cases p j with e|⟨i,e⟩|⟨i,e⟩ <;> rw [e]
  · exact ⟨1, by simp⟩
  · exact h _
  · obtain ⟨q,hq⟩ := h i
    exact ⟨p*q,by simp [hq]⟩

end Arrangement

namespace ClockData

variable {c : ClockData Leg} [Fintype Leg] {p : ℕ} {l : List Leg} {w : c.Panel → ℝ}

lemma Native.permeable (h : c.Native p l w) :
    ∀ᶠ v in 𝓝 w, c.Native p l v := by
  have ord : ∀ᶠ v in 𝓝 w, ∀ i j, w i < w j → v i < v j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : w i < w j
    · exact ((isOpen_lt (continuous_apply i) (continuous_apply j)).eventually_mem h).mono fun _ k _ => k
    · exact Eventually.of_forall fun _ k => (h k).elim
  have pos : ∀ᶠ v in 𝓝 w, ∀ i, 0 < v i :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto w).eventually (lt_mem_nhds (h.pos i))
  have gap : ∀ᶠ v in 𝓝 w, ∀ i j : Leg, v (.inl j) < (p:ℝ) * v (.inl i) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (isOpen_lt (f := fun v : c.Panel → ℝ => v (.inl j))
          (g := fun v => (p:ℝ) * v (.inl i)) (by fun_prop) (by fun_prop)).eventually_mem
        (h.ratio i j)
  filter_upwards [ord,pos,gap] with v ord pos gap
  exact ⟨pos,h.pairwise.imp (ord _ _),gap⟩

lemma Native.rat_above (h : c.Native p l w) :
    ∃ᶠ v in 𝓝 w, c.Native p l v ∧ AllQuot v ∧ w ≤ v := by
  have ex (n : ℕ) (i) : ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo (w i) (w i + 1/(n+1:ℝ)) :=
    exists_rat_btwn (lt_add_of_pos_right _ (by positivity))
  choose q hq using ex
  let v (n) (i) : ℝ := q n i
  have lim : Tendsto v atTop (𝓝 w) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds ?_ (fun n => (hq n i).1.le) (fun n => (hq n i).2.le)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (w i)
  intro no
  obtain ⟨n, hn, vn⟩ := (lim.eventually (no.and h.permeable)).exists
  exact hn ⟨vn,fun _ => ⟨_,rfl⟩,fun i => (hq n i).1.le⟩

end ClockData
end OAI.NumberTheory.Langlands.LatticeModifications
