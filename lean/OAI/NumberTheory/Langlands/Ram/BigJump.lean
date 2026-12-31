module

public import OAI.NumberTheory.Langlands.Ram.EndField
import OAI.NumberTheory.Langlands.Ram.GaloisSize
import OAI.NumberTheory.Langlands.Ram.JumpBuild
import OAI.NumberTheory.Langlands.Ram.ExtensionSize

/-!
# Arbitrarily large final jumps; strictness of absolute upper filtration

Via the polynomial jump tower construction, then passing to a
normal envelope (the last upper break persists).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

open Analysis.Langlands

open Filter
open scoped Topology

open IntermediateField

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma upperSize_mono {L M : IntermediateField K (AlgClosure K)}
    [FiniteDimensional K L] [FiniteDimensional K M] (h : L ≤ M) (r : ℝ) :
    upperSize K L r ≤ upperSize K M r := by
  rw [← relIndex_fixing_upper, ← relIndex_fixing_upper]
  apply Subgroup.relIndex_le_of_le_left
  · intro σ hσ
    rw [M.mem_fixingSubgroup_iff] at hσ
    exact (L.mem_fixingSubgroup_iff σ).mpr fun x hx ↦ hσ x (h hx)
  · rw [relIndex_fixing_upper]
    exact (upperSize_pos ..).ne'

theorem exists_final_large (r : ℚ) (hr : 0 ≤ r) (N : ℕ) :
    ∃ L : FiniteGaloisIntermediateField K (AlgClosure K),
      Ended K L r ∧ N ≤ upperSize K L r := by
  obtain ⟨L,_,_,_,_,he,hn⟩ := exists_ended_large K r hr N
  have := LocalFld.finiteDimensional K L
  let f : L →ₐ[K] AlgClosure K := IsAlgClosed.lift
  let F := f.fieldRange
  have : FiniteDimensional K F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have h (s) : upperSize K F s = upperSize K L s := by
    rw [← relIndex_fixing_upper]
    apply relIndex_upper_aux f
    intro σ
    rw [F.mem_fixingSubgroup_iff]
    constructor
    · exact fun h x ↦ h (f x) ⟨x,rfl⟩
    · rintro h _ ⟨x,rfl⟩; exact h x
  refine ⟨⟨normalClosure K F (AlgClosure K)⟩,?_,?_⟩
  · exact (ended_normalClosure F _).mpr fun s hs ↦ (h s).trans (he s hs)
  · exact (hn.trans (h r).symm.le).trans (upperSize_mono K F.le_normalClosure r)

theorem exists_big_jump (r : ℚ) (hr : 0 < r) (N : ℕ) :
    ∃ L : FiniteGaloisIntermediateField K (AlgClosure K),
      upperPlus K L r = ⊥ ∧ N ≤ Nat.card (upper K L r) := by
  simp only [upperPlus_eq_bot,card_upper]
  exact exists_final_large K r hr.le N

theorem relIndex_across (r : ℚ) (hr : 0 ≤ r) {H G : Subgroup (AbsGal K)}
    (h : H ≤ AbsGal.upperPlus K r) (g : AbsGal.upper K r ≤ G) :
    H.relIndex G = 0 := by
  by_contra hn
  obtain ⟨L,e,k⟩ := exists_final_large K r hr (H.relIndex G + 1)
  let F := L.toIntermediateField
  have he : H ≤ F.fixingSubgroup :=
    h.trans ((le_iff_le ..).mp ((le_endField F _).mpr e))
  have bound : upperSize K F r ≤ H.relIndex G := by
    rw [← relIndex_fixing_upper]
    exact le_trans (Subgroup.relIndex_le_of_le_left he
      (mt (Subgroup.relIndex_eq_zero_of_le_right g) hn))
      (Subgroup.relIndex_le_of_le_right g hn)
  exact Nat.not_succ_le_self _ (k.trans bound)

theorem relIndex_upper_zero {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    (AbsGal.upper K s).relIndex (AbsGal.upper K r) = 0 := by
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn hrs
  exact relIndex_across K t (by exact_mod_cast hr.trans h₁.le)
    (AbsGal.upper_le_upperPlus K h₂) (AbsGal.upper_antitone K h₁.le)

theorem exists_short_height (c : ℝ) (hc : 1 < c) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : FiniteGaloisIntermediateField K (AlgClosure K),
      upperSize K L (c-1) = 1 ∧ height K L c < ε := by
  obtain ⟨t,h₁,h₂⟩ := exists_rat_btwn (show max 0 (c-1-ε/2) < c-1 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨ht,ht'⟩ := max_lt_iff.mp h₁
  obtain ⟨N,hN⟩ := exists_nat_gt (((t:ℝ)+1)/(ε/2))
  obtain ⟨L,e,k⟩ := exists_final_large K t (by exact_mod_cast ht.le) N
  have hz := e (c-1) h₂
  refine ⟨L,hz,?_⟩
  have hx := height_tangent K L ((t:ℝ)+1) c
  rw [hz,Nat.cast_one,one_mul] at hx
  have hs := upperSize_mul_height_le K L ((t:ℝ)+1)
  rw [add_sub_cancel_right] at hs
  have he : (0:ℝ) < upperSize K L t := by exact_mod_cast upperSize_pos K L _
  have hk : height K L (t+1 : ℝ) < ε/2 := by
    apply lt_of_mul_lt_mul_left _ he.le
    exact hs.trans_lt ((div_lt_iff₀ (by positivity)).mp
      (hN.trans_le (by exact_mod_cast k)))
  linarith

theorem size_height_anti {L M : IntermediateField K (AlgClosure K)}
    [FiniteDimensional K L] [FiniteDimensional K M] (h : L ≤ M) (c : ℝ) :
    upperSize K M (c-1) * height K M c ≤ upperSize K L (c-1) * height K L c := by
  let := normedAlgebraOfIsometry (inclusion h).toRingHom (fun _ _ ↦ rfl)
  exact size_height_extension_le K L M c

theorem tendsto_size_height (c : ℝ) (hc : 1 < c) :
    Tendsto (fun L : FiniteGaloisIntermediateField K (AlgClosure K) ↦
      upperSize K L (c-1) * height K L c) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    exact Eventually.of_forall fun L ↦ hb.trans_le
      (mul_nonneg (Nat.cast_nonneg _) ((height_pos K L).mpr (by linarith)).le)
  · intro ε hε
    obtain ⟨L,e,h⟩ := exists_short_height K c hc ε hε
    filter_upwards [eventually_ge_atTop L] with M hM
    exact (size_height_anti K (show L.toIntermediateField ≤ M.toIntermediateField from hM)
      c).trans_lt (by rw [e,Nat.cast_one,one_mul]; exact h)

end OAI.NumberTheory.Langlands.Ram
