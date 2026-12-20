module

public import OAI.NumberTheory.ShaFiniteness.Spec.Theta
public import OAI.NumberTheory.ShaFiniteness.Spec.Fresh
import OAI.NumberTheory.ShaFiniteness.Spec.Avoid
import Mathlib.FieldTheory.Galois.GaloisClosure
import OAI.NumberTheory.RankCircuits.EC.Metric
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Pole adjunction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real

attribute [local instance] pads

variable {L N : Amb} [NumberField N] {q : Nat.Primes}

lemma calm_sup (h : Unram N q) : Calm L (L ⊔ N) q :=
  ⟨le_sup_left, fun e g hg hf => hf.sup (Pads.unram_iff_inertia.mp h e g hg)⟩

private lemma supGen {k F : Type} [Field k] [Field F] [Algebra k F]
    (M N : IntermediateField k F) (_h : IsGalois k M) (_h' : IsGalois k N) :
    IsGalois k ↥(M ⊔ N) := inferInstance

lemma normal_sup (M N : Amb) [h : IsGalois ℚ M] [h' : IsGalois ℚ N] :
    IsGalois ℚ ↥(M ⊔ N) := supGen M N h h'

theorem pole (E : Geo) (L : Amb) [NumberField L] [IsGalois ℚ L]
    (S T : Finset Nat.Primes) (good : ∀ q ∉ S, E.Good q)
    (Z : Set Pt) (hf : Z.Finite) (hz : ∀ z ∈ Z, z ∈ Algebraic E) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (b : Pt),
      L ≤ K ∧ (∀ q ∈ T, q ∉ S → Calm L K q) ∧
      (∀ q ∈ S, diffLog K q ≤ diffLog L q + 2 * fee S q) ∧
      b ∈ Defined E K ∧ IsOfFinAddOrder b ∧
      ∀ z ∈ Z, ∀ q ∉ S, q ∈ T ∨ ¬Unram K q →
        ∀ (e : Pad q) (k : ℕ), E.delta (.fin e) ((2^k : ℕ) • (b+z)) = 1 := by
  classical
  obtain ⟨U,hU⟩ := out_finset (cofinite_unram L)
  let V := S ∪ (T ∪ U)
  obtain ⟨l,hl,h2,hc⟩ := fresh E S V Finset.subset_union_left
  obtain ⟨l',hl',h2',hc'⟩ := fresh E S (insert l V)
    (Finset.subset_union_left.trans (Finset.subset_insert ..))
  rw [Finset.mem_insert, not_or] at hl'
  obtain ⟨B,hB⟩ := red_all E (insert l (insert l' V)) Z hf hz
  obtain ⟨x,hx⟩ := exists_order (l.val ^ B) (NeZero.pos _)
  obtain ⟨y,hy⟩ := exists_order (l'.val ^ B) (NeZero.pos _)
  let M := gridField E (l.val ^ B)
  let N := gridField E (l'.val ^ B)
  let K := L ⊔ (M ⊔ N)
  have := normal_sup M N
  have calm (q) (hq : q ∉ S) (ha : q ≠ l) (hb : q ≠ l') : Calm L K q :=
    calm_sup (Pads.unram_sup
      (unram_gridField (good q hq)
        (fun h => prime_not_dvd ha (q.property.dvd_of_dvd_pow h)))
      (unram_gridField (good q hq)
        (fun h => prime_not_dvd hb (q.property.dvd_of_dvd_pow h))))
  refine ⟨K,inferInstance,normal_sup L (M ⊔ N),x+y,le_sup_left,?_,?_,?_,?_,?_⟩
  · intro q hq hs
    have hv : q ∈ V := by simp [V,hq]
    exact calm q hs (ne_of_mem_of_not_mem hv hl) (ne_of_mem_of_not_mem hv hl'.2)
  · intro q hq
    apply (Ram.diffLog_sup ..).trans
    rw [two_mul]
    exact add_le_add le_rfl
      ((Ram.diffLog_sup ..).trans (add_le_add (hc B q hq) (hc' B q hq)))
  · exact (Defined E K).add_mem
      (Defined.mono (le_sup_left.trans le_sup_right) (grid_defined E _ (grid_of_order hx)))
      (Defined.mono (le_sup_right.trans le_sup_right) (grid_defined E _ (grid_of_order hy)))
  · exact (addOrderOf_pos_iff.mp (hx.symm ▸ NeZero.pos _)).add
      (addOrderOf_pos_iff.mp (hy.symm ▸ NeZero.pos _))
  · intro z hz' q hs hq e k
    rw [E.delta_good e (good q hs)]
    refine avoid_pair E (Ne.symm hl'.1) h2 h2' hx hy e (hB q ?_ e z hz') k
    simp [V,hs]
    refine or_iff_not_imp_left.mpr fun a => or_iff_not_imp_left.mpr fun b => ?_
    refine or_iff_not_imp_right.mpr fun c => ?_
    exact hq.resolve_right (not_not.mpr ((calm q hs a b).unram (hU q c)))

end OAI.NumberTheory.ShaFiniteness.Spec
