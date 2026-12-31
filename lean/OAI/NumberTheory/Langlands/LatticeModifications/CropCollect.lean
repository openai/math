module

public import OAI.NumberTheory.Langlands.Revenue
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic

/-!
# Cropping assembly

Suppose K exhausts revenue μ. For a region U, put
`K'(z) := K(U ⊓ z)` and similarly for μ'.
Collecting K' through any mask Ω amounts to collecting K through
the restriction of Ω, keeping all the test maps on the nose:
a useful feature of building the collector by ε against the exact
assembly predicate. We check the predicates coincide.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} [Abel C] {M : Type*} [GeneralizedBooleanAlgebra M]
  {V X : C} {K : M → Sb V} {μ : M → ℝ} {b : M → Mor V X}

theorem Contrib.crop_iff (h : Antitone K) (z : K ⊥ = ⊤) (U Ω : M) :
    Contrib Ω (fun a => K (U ⊓ a)) b ↔ Contrib (U ⊓ Ω) K b := by
  constructor
  · intro v
    have base (a : M) : b (U ⊓ a) = b a := by
      have i := v.kill (a \ U)
      rw [inf_comm, (le_sdiff.mp (le_refl (a \ U))).2.eq_bot, z] at i
      rw [inf_comm]
      refine Eq.trans ?_ (v.add.split a U).symm
      rw [show b (a \ U) = 0 from
        Mor.ext fun x => by simpa using Mor.mem_ker.mp (i (Sb.mem_top x)), zero_add]
    exact ⟨v.add, fun _ => by rw [inf_assoc, base, v.supp],
      fun _ => (h inf_le_right).trans (v.kill _)⟩
  · intro v
    have base (a c : M) (le : U ⊓ Ω ≤ c) : b (c ⊓ a) = b a := by
      rw [← v.supp, ← inf_assoc, inf_eq_left.mpr le, v.supp]
    exact ⟨v.add, fun _ => base _ _ inf_le_right, fun a => by
      have p := v.kill (U ⊓ a)
      rwa [base _ _ inf_le_left] at p⟩

variable [Measured C]

namespace Revenue

variable (h : Revenue K μ)
include h

theorem crop (U : M) :
    Revenue (fun a => K (U ⊓ a)) (fun a => μ (U ⊓ a)) where
  anti := fun _ _ le => h.anti (inf_le_inf_left _ le)
  mass := h.mass.inf _
  bound _ := h.bound _
  bot := by rw [inf_bot_eq, h.bot]
  sup _ _ := by rw [inf_sup_left, h.sup]
  attain Ω ε pos := by
    classical
    obtain ⟨p, hp⟩ := h.attain (U ⊓ Ω) ε pos
    refine ⟨p.extendOfLE inf_le_right, hp.trans ?_⟩
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (p.parts_subset_extendOfLE inf_le_right)
      (fun _ _ _ => (len C).nonneg _))
    exact le_of_eq (Finset.sum_congr rfl fun i hi =>
      by rw [inf_eq_right.mpr ((p.le hi).trans inf_le_left)])

variable [LengthComplete C]

private lemma sale (Ω : M) :
    (∃ ν, Assembly Ω K ν b) ↔ Assembly Ω K μ b := by
  refine ⟨?_, fun v => ⟨_,v⟩⟩
  rintro ⟨ν, v⟩
  refine ⟨v.toContrib, h.toMaskBound, le_antisymm ?_ ?_, v.generates⟩

  · have p := v.span_le h.toMaskBound
    rwa [v.span, Sb.rk_top] at p
  · rw [v.attains]
    refine le_of_forall_pos_le_add fun ε pos => sub_le_iff_le_add.mp ?_
    obtain ⟨p, hp⟩ := h.attain Ω ε pos
    exact hp.trans ((Finset.sum_le_sum (fun _ _ => v.bound _)).trans_eq (v.mass.sum_parts _))

theorem collect_crop (U Ω : M) :
    collect Ω (fun a => K (U ⊓ a)) = collect (U ⊓ Ω) K := by
  unfold collect
  refine congrArg Classical.epsilon (funext fun d => propext ?_)
  rw [h.sale, (h.crop U).sale]
  exact ⟨fun v => ⟨(Contrib.crop_iff h.anti h.bot U Ω).mp v.toContrib,
      h.toMaskBound, v.attains, v.generates⟩,
    fun v => ⟨(Contrib.crop_iff h.anti h.bot U Ω).mpr v.toContrib,
      (h.crop _).toMaskBound, v.attains, v.generates⟩⟩

end Revenue
end OAI.NumberTheory.Langlands.LatticeModifications
