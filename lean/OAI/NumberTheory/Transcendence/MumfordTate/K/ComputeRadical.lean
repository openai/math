module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
public import OAI.NumberTheory.Transcendence.Groups.Group.Commutator
public import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber
public import OAI.NumberTheory.Transcendence.Eff.MatrixESA
import OAI.NumberTheory.Transcendence.Groups.Structure.NilExp

/-!
# Computing the unipotent radical and lower central series

Uniformly on GL subgroups with effective semialgebraic description.
The radical is exactly the subgroup stabilizing the unipotent locus under
all translates; the forward implication follows by considering the quotient,
and the converse is obvious. Then lower central series can be computed by
taking commutators, with the word length bound for connected groups.
-/

public section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups Set

section Criterion

private theorem preserving {X : Type} [Group X] (G : Subgroup X) (P : X → Prop) :
    ∃ H : Subgroup X, G ≤ Subgroup.normalizer H ∧
      ∀ g, g ∈ H ↔ g ∈ G ∧ ∀ x ∈ G, ∀ y ∈ G, P (x * g * y) ↔ P (x * y) := by
  let H : Subgroup X := {
    carrier := {g | g ∈ G ∧ ∀ x ∈ G, ∀ y ∈ G, P (x * g * y) ↔ P (x * y)}
    one_mem' := ⟨one_mem _, fun x _ y _ => by rw [mul_one]⟩
    mul_mem' := by
      intro a b ha hb
      refine ⟨mul_mem ha.1 hb.1, fun x hx y hy => ?_⟩
      rw [← mul_assoc, hb.2 _ (mul_mem hx ha.1) _ hy]
      exact ha.2 _ hx _ hy
    inv_mem' := by
      intro a ha
      refine ⟨inv_mem ha.1, fun x hx y hy => ?_⟩
      rw [← ha.2 _ (mul_mem hx (inv_mem ha.1)) _ hy, inv_mul_cancel_right] }
  have conj {a g : X} (ha : a ∈ G) (hg : g ∈ H) : a * g * a⁻¹ ∈ H := by
    refine ⟨mul_mem (mul_mem ha hg.1) (inv_mem ha), fun x hx y hy => ?_⟩
    simpa only [mul_assoc, mul_inv_cancel_left] using
      hg.2 _ (mul_mem hx ha) _ (mul_mem (inv_mem ha) hy)
  exact ⟨H, fun a ha _ => ⟨conj ha, fun h => by
    simpa [← mul_assoc] using conj (inv_mem ha) h⟩, fun _ => .rfl⟩

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

theorem Groups.ZClosed.mem_radical_iff [StructureTheory] [Chevalley]
    (hG : ZClosed (G : Set (GL n ℂ))) (g : GL n ℂ) :
    g ∈ unipotentRadical G ↔
      g ∈ G ∧ ∀ x ∈ G, ∀ y ∈ G, IsUnip (x * g * y) ↔ IsUnip (x * y) := by
  constructor
  · intro hg
    have hg' := unipotentRadical_le G hg
    refine ⟨hg', fun x hx y hy => ?_⟩
    obtain ⟨_,q,r,hq⟩ :=
      hG.theory.radical_closed.exists_normal_quotient hG.theory.radical_normal
    have eq (a : G) : IsUnip a.val ↔ IsUnip (q a) := by
      refine ⟨hG.theory.map_isUnip q r, fun h => ?_⟩
      have hk := (hG.theory.map_ssPart q r a).trans h.ssPart_eq
      rw [← q.mem_ker, hq] at hk
      change ssPart a.val ∈ unipotentRadical G at hk
      rw [← ssPart_mul_uPart a.val,
        (hG.theory.radical_unipotent hk).eq_one_of_isSS (isSS_ssPart _), one_mul]
      exact isUnip_uPart _
    have h : q ⟨g,hg'⟩ = 1 := by rw [← q.mem_ker, hq]; exact hg
    change IsUnip ((⟨x,hx⟩ : G) * ⟨g,hg'⟩ * ⟨y,hy⟩).val ↔ IsUnip ((⟨x,hx⟩ : G) * ⟨y,hy⟩).val
    rw [eq,eq,map_mul,map_mul,h,mul_one,map_mul]
  · obtain ⟨H,hn,e⟩ := preserving G IsUnip
    rw [← e]
    refine fun hg => le_unipotentRadical (fun a ha => ((e a).mp ha).1) hn ?_ hg
    intro a ha
    simpa only [one_mul,mul_one,isUnip_one,iff_true] using
      ((e a).mp ha).2 1 (one_mem _) 1 (one_mem _)

end Criterion

namespace Effective

open scoped Pointwise commutatorElement

variable [ESABase]

local macro "IDX " n:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n],
    finData $n ⟶ₑ $t)

@[effect] lemma esa_isUnip :
    Can (ECODE X, IDX n, SAINPUT f : X → GL n ℂ,
      esa (fun x => IsUnip (f x))) := by
  simp only [IsUnip, isNilpotent_iff_pow_card]
  esa_eff

lemma can_unipotentRadical [StructureTheory] [Chevalley] :
    Can (IDX n, ALL (G : Subgroup (GL n ℂ)) (_ : ZClosed (G : Set (GL n ℂ))),
      esa (· ∈ G) ⟶ₑ esa (· ∈ unipotentRadical G)) := by
  eff_intro' n G hG
  simp only [hG.mem_radical_iff]
  esa_eff

lemma can_pow_pointwise :
    Can (IDX n, ALL s : Set (GL n ℂ), esa (· ∈ s) ⟶ₑ
      INPUT k : ℕ, esa (· ∈ s ^ k)) := by
  eff_intro n _ _ _ _ s _
  eff_apply can_nat_induction
  · simp only [pow_zero, mem_one]
    esa_eff
  · simp only [pow_succ, mem_mul]
    esa_eff

lemma can_commutator_of_connected :
    Can (IDX n, ALL (G H : Subgroup (GL n ℂ))
      (_ : ZClosed (G : Set (GL n ℂ))) (_ : ZConnected (G : Set (GL n ℂ))),
        esa (· ∈ G) ⟶ₑ esa (· ∈ H) ⟶ₑ esa (· ∈ ⁅G,H⁆)) := by
  eff_intro n _ _ _ _ G H hc hi _ _
  eff_change esa (· ∈ ((⁅G,H⁆ : Subgroup (GL n ℂ)) : Set (GL n ℂ)))
  rw [← pow_simpleCommutators hc hi
    (Nat.mul_le_mul_left 2 (zdim_le_univ.trans zdim_univ_GL.le))]
  eff_apply can_pow_pointwise
  · eff
  · simp only [simpleCommutators, mem_ofPred_eq, commutatorElement_def]
    esa_eff
  · eff

lemma can_lowerCentralSeries :
    Can (IDX n, ALL (G : Subgroup (GL n ℂ))
      (_ : ZClosed (G : Set (GL n ℂ))) (_ : ZConnected (G : Set (GL n ℂ))),
        esa (· ∈ G) ⟶ₑ INPUT k, esa (· ∈ G.lowerCentralSeries k)) := by
  eff_intro n _ _ _ _ G hc hi _
  eff_apply can_nat_induction
  · rw [Subgroup.lowerCentralSeries_zero]; eff
  · eff_intro k _
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
    eff_apply can_commutator_of_connected n G _ hc hi <;> eff

end Effective
end OAI.NumberTheory.Transcendence
