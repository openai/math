module

public import OAI.NumberTheory.Langlands.Mask.Rich
public import OAI.NumberTheory.Langlands.LatticeModifications.Existence
public import OAI.NumberTheory.Langlands.LatticeModifications.Resolves.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Sum

/-!
# Revenue criterion for assembly

Index the contributions by masks. Suppose their individual (effective) kernels are given in
advance, form a `Resolves` family, and are revenue-exhausting: one can approximate the revenue
(attain full length) by counting the colengths of the pieces of a partition of the mask.
These data lead to an assembly. We can test a prospective assembly from these kernels, the
existence of projections and the total length. This form is useful in passing to limits of
assemblies, since the test does not require a bound on convergence speeds.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {C : Ac} [Abel C] [Measured C]
variable {V X : C} {M : Type*} [GeneralizedBooleanAlgebra M] {K : M → Sb V} {μ : M → ℝ}

/-- Resolved and revenue-exhausting. -/
structure Revenue (K : M → Sb V) (μ : M → ℝ) : Prop
    extends MaskBound K μ, Resolves K where
  attain (Ω : M) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Finpartition Ω, μ Ω - ε ≤ ∑ i ∈ p.parts, len C (K i).quot


private theorem upper_rk (b : Mor V X) (L : Sb V) (h : b.ker ≤ L) :
    len C L.quot ≤ (len C).rk b := by
  refine le_of_add_le_add_left (a := (len C).sb b.ker) ?_
  rw [Length.ker_add_rk, ← (len C).sb_add_quot L]
  exact add_le_add_left ((len C).sb_mono h) _

namespace Revenue

variable (r : Revenue K μ)
include r

theorem captures (Ω : M) : Captures Ω K μ where
  toMaskBound := r.toMaskBound
  rich ε hε := by
    obtain ⟨p, hp⟩ := r.attain Ω ε hε
    refine ⟨p, fun q hqp ↦ ?_⟩
    rw [Stage.rk_refine]
    refine hp.trans (Finset.sum_le_sum fun i hi ↦ upper_rk _ _ ?_)
    simpa [inf_eq_right.mpr (p.le hi)] using
      r.ker_send (K := K) (f := aid V) (by simp) ((Mask.decides_part hi).mono hqp)

theorem ker_eq [LengthComplete C] {Ω : M} {b : M → Mor V X}
    (h : Assembly Ω K μ b) (i : M) :
    (b i).ker = K (Ω ⊓ i) := by
  refine le_antisymm ?_ ?_
  · simpa using h.ker_le r.toResolves (f := aid V) (by simp) i
  · simpa [h.supp] using h.kill (Ω ⊓ i)

/-- Test for assembly without quantifying convergence. -/
theorem assembly {Ω : M} {b : M → Mor V X}
    (c : Contrib Ω K b) (ker : ∀ i ≤ Ω, (b i).ker ≤ K i)
    (proj : ∀ i, ∃ g : Mor X X, ∀ j, b j ≫ₐ g = b (i ⊓ j))
    (len_eq : len C X = μ Ω) : Assembly Ω K μ b where
  toContrib := c
  toMaskBound := r.toMaskBound
  attains := len_eq
  generates S hS := by
    suffices μ Ω ≤ rk S from by
      by_contra hn
      rw [← len_eq, ← Sb.rk_top] at this
      exact (rk_strictMono (lt_top_iff_ne_top.mpr hn)).not_ge this
    refine le_of_forall_pos_le_add fun ε he ↦ ?_
    obtain ⟨p, hp⟩ := r.attain Ω ε he
    refine sub_le_iff_le_add.mp <| hp.trans ?_
    have e : ∑ i ∈ p.parts, len C (K i).quot ≤ ∑ i ∈ p.parts, (len C).rk (b i) :=
      Finset.sum_le_sum fun i hi ↦ upper_rk _ _ (ker _ (p.le hi))
    apply e.trans
    rw [← rk_sup_orthogonal p.parts]
    · exact rk_mono (Finset.sup_le fun i _ ↦ hS i)
    · intro i hi
      obtain ⟨g, hg⟩ := proj i
      refine ⟨g, by rw [hg, inf_idem], fun j hj hn ↦ ?_⟩
      rw [hg, show i ⊓ j = ⊥ from (p.disjoint hi hj hn.symm).eq_bot, c.add.bot]

end Revenue

end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.Mask

open Filter

variable {M L : Type*} [GeneralizedBooleanAlgebra M] [Lattice L] [Ranked L]
  {x : M → L} {μ : M → ℝ}

theorem rich_iff (mass : Add μ) :
    Rich x μ ↔ ∀ Ω : M, ∀ ε > 0, ∃ p : Finpartition Ω,
      μ Ω - ε ≤ ∑ i ∈ p.parts, rk (x i) := by
  simp only [Rich, deficit, Finset.sum_sub_distrib, mass.sum_parts]
  constructor
  · intro h Ω ε he
    obtain ⟨p, hp⟩ := h Ω ε he
    exact ⟨p, sub_le_comm.mp hp.le⟩
  · intro h Ω ε he
    obtain ⟨p, hp⟩ := h Ω (ε / 2) (half_pos he)
    exact ⟨p, (sub_le_comm.mp hp).trans_lt (half_lt_self he)⟩

variable [OrderBot L]

theorem split_iff :
    Split x μ ↔ x ⊥ = ⊥ ∧ (∀ a b, x (a ⊔ b) = x a ⊔ x b) ∧ ∀ a, rk (x a) ≤ μ a := by
  classical
  constructor
  · intro s
    refine ⟨?_, fun a b ↦ le_antisymm ?_ (sup_le (s.mono le_sup_left) (s.mono le_sup_right)),
      s.bound⟩
    · let p : Finpartition (⊥ : M) := Classical.ofNonempty
      rw [← s.split ⊥ p]
      exact bot_unique (Finset.sup_le fun i hi ↦ ((p.ne_bot hi) (le_bot_iff.mp (p.le hi))).elim)
    · obtain ⟨p, hp⟩ := (eventually_decides (a ⊔ b) a).exists
      rw [← s.split _ p]
      refine Finset.sup_le fun i hi ↦ ?_
      rcases hp i hi with h | h
      · exact le_sup_of_le_left (s.mono h)
      · apply le_sup_of_le_right
        apply s.mono
        calc i = i ⊓ (a ⊔ b) := (inf_eq_left.mpr (p.le hi)).symm
             _ ≤ b := by rw [inf_sup_left, h.eq_bot, bot_sup_eq]; exact inf_le_right
  · rintro ⟨z, f, g⟩
    refine ⟨?_, ?_, g⟩
    · exact fun a b h ↦ sup_eq_right.mp (by rw [← f, sup_eq_right.mpr h])
    · have h (s : Finset M) : s.sup x = x (s.sup id) := by
        induction s using Finset.induction_on with
        | empty => simp [z]
        | insert a s _ ih => rw [Finset.sup_insert, ih, Finset.sup_insert, f]; rfl
      exact fun _ p ↦ by rw [h, p.sup_parts]

end OAI.NumberTheory.Langlands.Mask

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Mask OrderDual

variable {M : Type*} [GeneralizedBooleanAlgebra M] {μ : M → ℝ}
  {C : Ac} [Abel C] [Measured C] {V : C} {K : M → Sb V}

theorem rk_flip (L : Sb V) : rk (toDual L) = len C L.quot := by
  rw [rk_toDual, sub_eq_iff_eq_add', Sb.rk_eq, Length.sb_add_quot]
  unfold Ranked.dualOffset
  have hb : BddBelow (Set.range (rk : Sb V → ℝ)) :=
    ⟨rk ⊥, by rintro _ ⟨x, rfl⟩; exact rk_mono bot_le⟩
  have ht : BddAbove (Set.range (rk : Sb V → ℝ)) :=
    ⟨rk ⊤, by rintro _ ⟨x, rfl⟩; exact rk_mono le_top⟩
  have b : (⨅ x : Sb V, rk x) = rk (⊥ : Sb V) :=
    le_antisymm (ciInf_le hb _) (le_ciInf fun _ ↦ rk_mono bot_le)
  have t : (⨆ x : Sb V, rk x) = rk (⊤ : Sb V) :=
    le_antisymm (ciSup_le fun _ ↦ rk_mono le_top) (le_ciSup ht _)
  rw [ite_eq_left ⟨hb, ht⟩, b, t, Sb.rk_bot, zero_add, Sb.rk_top]

theorem revenue_iff (m : Mask.Add μ) :
    Revenue K μ ↔ Split (toDual ∘ K) μ ∧ Rich (toDual ∘ K) μ := by
  rw [split_iff, rich_iff m]
  simp only [Function.comp_apply, rk_flip]
  constructor
  · intro h
    exact ⟨⟨h.bot, h.sup, h.bound⟩, h.attain⟩
  · rintro ⟨⟨z, g, b⟩, r⟩
    change ∀ a d, K (a ⊔ d) = K a ⊓ K d at g
    exact ⟨⟨fun _ _ h ↦ inf_eq_right.mp (by rw [← g, sup_eq_right.mpr h]), m, b⟩, ⟨z, g⟩, r⟩

end OAI.NumberTheory.Langlands.LatticeModifications
