module

public import OAI.NumberTheory.Transcendence.ACF.Algebra
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# Symbolic polynomials

Rules for symbolic `MvPolynomial I w.K`. See also Defs, Core, Algebra.
Assume `decEqE I` for most operations; `finData I` for quantification
with a degree bound.

Also evaluation of static polynomial inputs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.ACF
open Effective MvPolynomial

namespace Mv

local macro "B " w:ident i:ident ", " b:term : term =>
  `(ALL ($w:ident : World) ($i:ident : Type) [ERep $i], decEqE $i ⟶ₑ $b)

@[effect] lemma sd_coeff :
    Can (ALL (w : World) (Γ : Scene w) (I : Type) [ERep I]
        (f : MvPolynomial I w.K),
      sd Γ f ⟶ₑ INPUT m, sd Γ (coeff m f)) := by
  eff_intro' w Γ I f +hf
  acf_rep at hf
  eff

lemma support :
    Can (ALL (w : World) (Γ : Scene w) (I : Type) [ERep I]
        (f : MvPolynomial I w.K),
      sd Γ f ⟶ₑ FIND s, f.support ⊆ s) := by
  eff_intro' w Γ I f +hf
  acf_rep at hf
  eff

variable [Logic]

@[effect] lemma sd_monomial :
    Can (B w I, INPUT d, mapper w (fun x : w.K => monomial (σ := I) d x)) := by
  classical
  eff_intro' w I d Γ x
  acf_rep
  eff_split
  · eff_use {d}
    · eff
    · exact support_monomial_subset ..
  eff_intro m
  rw [coeff_monomial]
  acf_eff

@[effect] lemma sd_C :
    Can (B w I, mapper w (fun x : w.K => C (σ := I) x)) := by
  eff_intro' w I Γ x
  acf_via monomial 0 x
  · acf_eff
  · rfl

@[effect] lemma sd_X :
    Can (B w I, INPUT i : I, constSym w (X (R := w.K) i)) := by
  eff_intro' w I i Γ
  acf_via monomial (Finsupp.single i 1) 1
  · acf_eff
  · rfl

@[effect] lemma add :
    Can (B w I, addSym w (MvPolynomial I w.K)) := by
  classical
  eff_intro' w I
  eff_split
  · eff_intro' Γ
    acf_via C 0
    · acf_eff
    · exact map_zero _
  eff_intro' Γ f g
  eff_obtain s hs := support w Γ I f
  · eff
  eff_obtain t ht := support w Γ I g
  · eff
  acf_rep
  eff_split
  · eff_use s ∪ t
    · eff
    · exact (support_add ..).trans (Finset.union_subset_union hs ht)
  simp only [coeff_add_apply]
  acf_eff

omit [Logic] in
lemma sum_eq {R I : Type} [CommSemiring R] {f : MvPolynomial I R}
    {s : Finset (I →₀ ℕ)} (hs : f.support ⊆ s) :
    ∑ m ∈ s, monomial m (coeff m f) = f := by
  rw [← Finset.sum_subset hs]
  · exact f.as_sum.symm
  · intro m _ hm
    have hz : coeff m f = 0 := notMem_support_iff.mp hm
    rw [hz, map_zero]

@[effect] lemma mul :
    Can (B w I, mulSym w (MvPolynomial I w.K)) := by
  eff_intro' w I
  eff_split
  · eff_intro' Γ
    acf_via C 1
    · acf_eff
    · exact map_one _
  eff_intro' Γ f g
  eff_obtain s hs := support w Γ I f
  · eff
  eff_obtain t ht := support w Γ I g
  · eff
  acf_via ∑ m ∈ s, ∑ n ∈ t, monomial (m+n) (coeff m f * coeff n g)
  · acf_eff
  · simp only [← monomial_mul_monomial, ← Finset.mul_sum, sum_eq ht, ← Finset.sum_mul, sum_eq hs]

omit [Logic] in
lemma liftAdd :
    Can (B w I, ALL (S : Type) [SRep w S] [AddCommMonoid S] (Γ : Scene w)
      (h : MvPolynomial I w.K →+ S) (f : MvPolynomial I w.K),
      addSym w S ⟶ₑ arity Γ ⟶ₑ
      (INPUT m, ALL x, sd Γ x ⟶ₑ sd Γ (h (monomial m x))) ⟶ₑ
      sd Γ f ⟶ₑ sd Γ (h f)) := by
  eff_intro' w I S Γ h f
  eff_obtain s hs := support w Γ I f
  · eff
  rw [← sum_eq hs, map_sum]
  acf_eff

@[effect] lemma neg :
    Can (B w I, mapper w (fun f : MvPolynomial I w.K => -f)) := by
  eff_intro' w I Γ f
  acf_via (C (-1)) * f
  · acf_eff
  · simp

@[effect] lemma smul :
    Can (B w I, mapper₂ w (fun (x : w.K) (f : MvPolynomial I w.K) => x • f)) := by
  eff_intro' w I Γ x f
  acf_via C x * f
  · acf_eff
  · exact (smul_eq_C_mul ..).symm

@[effect] lemma branching :
    Can (B w I, branch w (MvPolynomial I w.K)) := by
  classical
  eff_intro' w I Γ p f g
  eff_obtain s hs := support w Γ I f
  · eff
  eff_obtain t ht := support w Γ I g
  · eff
  acf_rep
  eff_split
  · eff_use s ∪ t
    · eff
    · split
      · exact hs.trans Finset.subset_union_left
      · exact ht.trans Finset.subset_union_right
  eff_intro m
  acf_via (if p then coeff m f else coeff m g)
  · acf_eff
  · by_cases hp : p <;> simp [hp]

@[effect 1200] lemma forall_finset :
    Can (ALL (w : World) (Γ : Scene w) (I : Type) [ERep I] (p : I → Prop),
      (INPUT i, sd Γ (p i)) ⟶ₑ
      INPUT s : Finset I, sd Γ (∀ i ∈ s, p i)) := by
  eff_intro' w Γ I p (s,hs)
  eff_obtain l hl := hs
  acf_via ∀ i ∈ l, p i
  · acf_eff
  · simp only [Finset.mem_def, ← hl, Multiset.mem_coe]

@[effect 1200] lemma exists_finset :
    Can (ALL (w : World) (Γ : Scene w) (I : Type) [ERep I] (p : I → Prop),
      (INPUT i, sd Γ (p i)) ⟶ₑ
      INPUT s : Finset I, sd Γ (∃ i ∈ s, p i)) := by
  eff_intro' w Γ I p s
  acf_via ¬∀ i ∈ s, ¬p i
  · acf_eff
  · simp

@[effect] lemma testing :
    Can (B w I, equality w (MvPolynomial I w.K)) := by
  eff_intro' w I Γ f g
  eff_obtain s hs := support w Γ I (f-g)
  · acf_eff
  acf_via ∀ m ∈ s, coeff m (f-g) = 0
  · acf_eff
  · simp only [← notMem_support_iff, ← sub_eq_zero (a := f), ← support_eq_empty]
    exact propext ⟨fun h => Finset.eq_empty_of_forall_notMem (fun m hm => h m (hs hm) hm), by simp +contextual⟩

@[effect] lemma sd_pderiv :
    Can (B w I, INPUT i : I,
      mapper w (fun f : MvPolynomial I w.K => pderiv i f)) := by
  eff_intro' w I i Γ f
  eff_apply liftAdd w I (MvPolynomial I w.K) Γ
    (pderiv i).toLinearMap.toAddMonoidHom f
  all_goals try acf_eff
  eff_intro' m x
  eff_change sd Γ (pderiv i (monomial m x))
  rw [pderiv_monomial]
  acf_eff

/-! ## Evaluation and maps -/

section
omit [Logic]

lemma lift :
    Can (B w I, ALL (S : Type) [SRep w S] [CommSemiring S] (Γ : Scene w)
      (h : MvPolynomial I w.K →+* S) (f : MvPolynomial I w.K),
      semiringSym w S ⟶ₑ arity Γ ⟶ₑ
      (ALL x, sd Γ x ⟶ₑ sd Γ (h (C x))) ⟶ₑ
      (INPUT i, sd Γ (h (X i))) ⟶ₑ sd Γ f ⟶ₑ sd Γ (h f)) := by
  eff_intro' w I S Γ h f
  eff_apply liftAdd w I S Γ h.toAddMonoidHom f
  all_goals try acf_eff
  eff_intro' m x
  eff_change sd Γ (h (monomial m x))
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  simp only [map_pow]
  acf_eff

local macro "T " w:ident i:ident r:ident s:ident ", " b:term : term =>
  `(ALL ($w:ident : World) ($i:ident $r:ident $s:ident : Type)
    [ERep $i] [ERep $r] [CommSemiring $r] [SRep $w $s] [CommSemiring $s],
    semiringSym $w $s ⟶ₑ $b)

lemma lift_static :
    Can (T w I R S, ALL (Γ : Scene w) (h : MvPolynomial I R →+* S),
      arity Γ ⟶ₑ (INPUT r, sd Γ (h (C r))) ⟶ₑ
      (INPUT i, sd Γ (h (X i))) ⟶ₑ INPUT f, sd Γ (h f)) := by
  eff_intro' w I R S Γ h
  eff_apply Effective.Mv.can_induction R I (fun f => sd Γ (h f))
  · rw [map_zero]; acf_eff
  · acf_eff
  · simp only [map_add]; acf_eff
  · simp only [map_mul]; acf_eff

@[effect low] lemma sd_eval₂Hom_static :
    Can (T w I R S, ALL (Γ : Scene w) (h : R →+* S) (g : I → S),
      arity Γ ⟶ₑ (INPUT r, sd Γ (h r)) ⟶ₑ sd Γ g ⟶ₑ
      INPUT f, sd Γ (eval₂Hom h g f)) := by
  eff_intro' w I R S Γ h g
  eff_apply lift_static w I R S Γ (eval₂Hom h g)
  · acf_eff
  · acf_eff
  · simp only [eval₂Hom_C]; acf_eff
  · simp only [eval₂Hom_X']; acf_eff

@[effect low] lemma sd_aeval_static :
    Can (T w I R S, ALL [Algebra R S] (Γ : Scene w) (g : I → S),
      arity Γ ⟶ₑ (INPUT r, sd Γ (algebraMap R S r)) ⟶ₑ sd Γ g ⟶ₑ
      INPUT f : MvPolynomial I R, sd Γ (aeval g f)) := by
  eff_intro' w I R S Γ g f
  eff_change sd Γ (eval₂Hom (algebraMap R S) g f)
  acf_eff

@[effect low] lemma sd_eval₂_static :
    Can (T w I R S, ALL (Γ : Scene w) (h : R →+* S) (g : I → S),
      arity Γ ⟶ₑ (INPUT r, sd Γ (h r)) ⟶ₑ sd Γ g ⟶ₑ
      INPUT f, sd Γ (eval₂ h g f)) := by
  eff_intro' w I R S Γ h g f
  eff_change sd Γ (eval₂Hom h g f)
  acf_eff

@[effect] lemma sd_eval₂Hom :
    Can (B w I, ALL (S : Type) [SRep w S] [CommSemiring S]
      (Γ : Scene w) (h : w.K →+* S) (g : I → S) (f : MvPolynomial I w.K),
      semiringSym w S ⟶ₑ arity Γ ⟶ₑ
      (ALL x, sd Γ x ⟶ₑ sd Γ (h x)) ⟶ₑ sd Γ g ⟶ₑ sd Γ f ⟶ₑ sd Γ (eval₂Hom h g f)) := by
  eff_intro' w I S Γ h g f
  eff_apply lift w I S Γ (eval₂Hom h g) f
  · acf_eff
  · acf_eff
  · acf_eff
  · simp only [eval₂Hom_C]; acf_eff
  · simp only [eval₂Hom_X']; acf_eff
  · acf_eff

@[effect] lemma sd_eval₂ :
    Can (B w I, ALL (S : Type) [SRep w S] [CommSemiring S]
      (Γ : Scene w) (h : w.K →+* S) (g : I → S) (f : MvPolynomial I w.K),
      semiringSym w S ⟶ₑ arity Γ ⟶ₑ
      (ALL x, sd Γ x ⟶ₑ sd Γ (h x)) ⟶ₑ sd Γ g ⟶ₑ sd Γ f ⟶ₑ sd Γ (eval₂ h g f)) := by
  eff_intro' w I S Γ h g f
  eff_change sd Γ (eval₂Hom h g f)
  acf_eff

@[effect] lemma sd_aeval :
    Can (B w I, ALL (S : Type) [SRep w S] [CommSemiring S] [Algebra w.K S]
      (Γ : Scene w) (g : I → S) (f : MvPolynomial I w.K),
      semiringSym w S ⟶ₑ arity Γ ⟶ₑ
      (ALL x, sd Γ x ⟶ₑ sd Γ (algebraMap w.K S x)) ⟶ₑ sd Γ g ⟶ₑ sd Γ f ⟶ₑ sd Γ (aeval g f)) := by
  eff_intro' w I S Γ g f
  eff_change sd Γ (eval₂Hom (algebraMap w.K S) g f)
  acf_eff

@[effect] lemma algebraMap_self :
    Can (ALL (w : World) (R : Type) [SRep w R] [CommSemiring R],
      mapper w (fun r => algebraMap R R r)) := by
  eff_intro' w R Γ r
  eff_change sd Γ r
  acf_eff

@[effect] lemma int_algebraMap :
    Can (ALL (w : World) (S : Type) [SRep w S] [Ring S],
      ringSym w S ⟶ₑ mapper w (fun r => algebraMap ℤ S r)) := by
  eff_intro' w S Γ r
  eff_change sd Γ (r : S)
  acf_eff

@[effect] lemma rat_algebraMap :
    Can (ALL (w : World) (S : Type) [SRep w S] [Field S] [Algebra ℚ S],
      fieldSym w S ⟶ₑ INPUT r : ℚ, constSym w (algebraMap ℚ S r)) := by
  eff_intro' w S r Γ
  rw [eq_ratCast]
  acf_eff

end

@[effect] lemma sd_eval :
    Can (B w I, mapper₂ w (fun (g : I → w.K) f => eval g f)) := by
  eff_intro' w I Γ g f
  eff_change sd Γ (aeval g f)
  acf_eff

@[effect] lemma sd_poly_algebraMap :
    Can (B w I, mapper w (fun x => algebraMap w.K (MvPolynomial I w.K) x)) := by
  eff_intro' w I Γ x
  eff_change sd Γ (C (σ := I) x)
  acf_eff

@[effect] lemma sd_rename :
    Can (B w I, ALL (J : Type) [ERep J], decEqE J ⟶ₑ
      INPUT h : I → J, mapper w (fun f : MvPolynomial I w.K => rename h f)) := by
  eff_intro' w I J h Γ f
  beta_reduce
  rw [rename_eq_aeval]
  eff_change sd Γ (aeval (fun i => (X (h i) : MvPolynomial J w.K)) f)
  acf_eff

@[effect low] lemma sd_map_static :
    Can (B w I, ALL (R : Type) [ERep R] [CommSemiring R] (Γ : Scene w)
        (h : R →+* w.K), arity Γ ⟶ₑ (INPUT r, sd Γ (h r)) ⟶ₑ
      INPUT f : MvPolynomial I R, sd Γ (map h f)) := by
  eff_intro' w I R Γ h
  eff_apply lift_static w I R (MvPolynomial I w.K) Γ (map h)
  · acf_eff
  · acf_eff
  · simp only [map_C]; acf_eff
  · simp only [map_X]; acf_eff

/-! ## Bounded quantification -/

omit [Logic] in
lemma can_exponents :
    Can (ALL (I : Type) [ERep I], finData I ⟶ₑ INPUT d : ℕ,
      FIND s : Finset (I →₀ ℕ), ∀ m, m ∈ s ↔ m.degree ≤ d) := by
  classical
  eff_intro' I d
  eff_obtain l hl : listAll I
  · eff
  let := Fintype.ofList l hl
  let f (x : I → Fin (d+1)) := Finsupp.equivFunOnFinite.symm (fun i => (x i).val)
  eff_have : getE f
  · eff_intro x
    eff_apply can_finsupp_of_bound _ _ _ Finset.univ (Finset.subset_univ _)
    · eff
    · eff_intro i _
      eff_change getE (x i).val
      eff
  eff_use ((Finset.univ.image f).filter fun m => m.degree ≤ d)
  · eff
  · intro m
    rw [Finset.mem_filter, and_iff_right_iff_imp, Finset.mem_image]
    exact fun hm => ⟨(fun i => ⟨m i, Nat.lt_succ_iff.mpr ((Finsupp.le_degree ..).trans hm)⟩),
      Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩

omit [Logic] in
@[effect 1200] lemma listAll_exponents :
    Can (ALL (I : Type) [ERep I], finData I ⟶ₑ INPUT d : ℕ,
      listAll {m : I →₀ ℕ // m.degree ≤ d}) := by
  eff_intro' I d
  eff_obtain s hs := can_exponents I d
  · eff
  · eff
  rw [← show (fun m => m ∈ s) = (fun m => m.degree ≤ d) from funext fun m => propext (hs m)]
  eff_change listAll ↥s
  eff

@[effect] lemma present_support :
    Can (B w I, INPUT s : Finset (I →₀ ℕ),
      presentSub (w := w) {f : MvPolynomial I w.K | f.support ⊆ s}) := by
  classical
  eff_intro' w I s
  eff_apply present_params w _ _ ↥s
    (fun x => ∑ m : ↥s, monomial m.val (x m))
  · ext f
    constructor
    · rintro ⟨x, rfl⟩ m hm
      by_contra h
      apply mem_support_iff.mp hm
      rw [coeff_sum]
      exact Finset.sum_eq_zero fun m' _ => by
        rw [coeff_monomial, ite_eq_right (show m'.val ≠ m from fun he => h (he ▸ m'.prop))]
    · exact fun hf => ⟨(fun m => coeff m.val f), (Finset.sum_attach _ _).trans (sum_eq hf)⟩
  all_goals acf_eff

omit [Logic] in
lemma totalDegree_le_iff {R I : Type} [CommSemiring R] (f : MvPolynomial I R) (d : ℕ) :
    f.totalDegree ≤ d ↔ ∀ m ∈ f.support, m.degree ≤ d :=
  Finset.sup_le_iff

@[effect] lemma present_degree :
    Can (ALL (w : World) (I : Type) [ERep I], finData I ⟶ₑ INPUT d : ℕ,
      presentSub (w := w) {f : MvPolynomial I w.K | f.totalDegree ≤ d}) := by
  eff_intro' w I d
  eff_obtain s hs := can_exponents I d
  · eff
  · eff
  simp only [totalDegree_le_iff, ← hs]
  eff_apply present_support w I s
  all_goals eff

@[effect] lemma present_pi_degree :
    Can (ALL (w : World) (I J : Type) [ERep I] [ERep J], finData I ⟶ₑ finData J ⟶ₑ
      INPUT d : ℕ,
      presentSub (w := w) {f : J → MvPolynomial I w.K | ∀ j, (f j).totalDegree ≤ d}) := by
  eff_intro' w I J d
  eff_apply presentSub_pi w J _ {f : MvPolynomial I w.K | f.totalDegree ≤ d}
  all_goals acf_eff

@[effect] lemma sd_totalDegree_le :
    Can (B w I, INPUT d : ℕ,
      mapper w (fun f : MvPolynomial I w.K => f.totalDegree ≤ d)) := by
  eff_intro' w I d Γ f
  eff_obtain s hs := support w Γ I f
  · eff
  acf_via ∀ m ∈ s, coeff m f ≠ 0 → m.degree ≤ d
  · acf_eff
  · simp only [totalDegree_le_iff, ← mem_support_iff]
    exact propext ⟨fun h m hm => h m (hs hm) hm, fun h m _ => h m⟩

@[effect 1200] lemma sd_exists_degree :
    Can (ALL (w : World) (I : Type) [ERep I] (Γ : Scene w)
        (p : MvPolynomial I w.K → Prop),
      finData I ⟶ₑ arity Γ ⟶ₑ sym Γ p ⟶ₑ
      INPUT d : ℕ, sd Γ (∃ f : MvPolynomial I w.K, f.totalDegree ≤ d ∧ p f)) := by
  eff_intro' w I Γ p d
  eff_apply sd_exists_mem w Γ _ {f : MvPolynomial I w.K | f.totalDegree ≤ d} p
  all_goals acf_eff

@[effect 1200] lemma sd_forall_degree :
    Can (ALL (w : World) (I : Type) [ERep I] (Γ : Scene w)
        (p : MvPolynomial I w.K → Prop),
      finData I ⟶ₑ arity Γ ⟶ₑ sym Γ p ⟶ₑ
      INPUT d : ℕ, sd Γ (∀ f : MvPolynomial I w.K, f.totalDegree ≤ d → p f)) := by
  eff_intro' w I Γ p d
  eff_apply sd_forall_mem w Γ _ {f : MvPolynomial I w.K | f.totalDegree ≤ d} p
  all_goals acf_eff

@[effect 1200] lemma sd_exists_pi_degree :
    Can (ALL (w : World) (I J : Type) [ERep I] [ERep J] (Γ : Scene w)
        (p : (J → MvPolynomial I w.K) → Prop),
      finData I ⟶ₑ finData J ⟶ₑ arity Γ ⟶ₑ sym Γ p ⟶ₑ
      INPUT d : ℕ, sd Γ (∃ f : J → MvPolynomial I w.K, (∀ j, (f j).totalDegree ≤ d) ∧ p f)) := by
  eff_intro' w I J Γ p d
  eff_apply sd_exists_mem w Γ _ {f : J → MvPolynomial I w.K | (∀ j, (f j).totalDegree ≤ d)} p
  all_goals acf_eff

@[effect 1200] lemma sd_forall_pi_degree :
    Can (ALL (w : World) (I J : Type) [ERep I] [ERep J] (Γ : Scene w)
        (p : (J → MvPolynomial I w.K) → Prop),
      finData I ⟶ₑ finData J ⟶ₑ arity Γ ⟶ₑ sym Γ p ⟶ₑ
      INPUT d : ℕ, sd Γ (∀ f : J → MvPolynomial I w.K, (∀ j, (f j).totalDegree ≤ d) → p f)) := by
  eff_intro' w I J Γ p d
  eff_apply sd_forall_mem w Γ _ {f : J → MvPolynomial I w.K | (∀ j, (f j).totalDegree ≤ d)} p
  all_goals acf_eff

/-! ## Interpreting coefficients individually -/

/-- Apply a function to nonzero coefficients.
For worlds, one can take h to be w.ι; or the ℚ-cast map.
Does not need h(0)=0. -/
def transcribe {I R S : Type} [CommSemiring R] [CommSemiring S]
    (h : R → S) (f : MvPolynomial I R) : MvPolynomial I S :=
  ∑ m ∈ f.support, monomial m (h (coeff m f))

omit [Logic] in
lemma transcribe_hom {I R S : Type} [CommSemiring R] [CommSemiring S]
    (h : R →+* S) (f : MvPolynomial I R) :
    transcribe h f = map h f :=
  calc
    _ = map h (∑ m ∈ f.support, monomial m (coeff m f)) := by
      simp only [transcribe, map_sum, map_monomial]
    _ = map h f := congrArg _ f.as_sum.symm

@[effect] lemma sd_transcribe :
    Can (B w I, ALL (R : Type) [CommSemiring R] [ERep R] (Γ : Scene w)
        (h : R → w.K),
      semiringOps R ⟶ₑ decEqE R ⟶ₑ arity Γ ⟶ₑ (INPUT r, sd Γ (h r)) ⟶ₑ
      INPUT f : MvPolynomial I R, sd Γ (transcribe h f)) := by
  unfold transcribe
  acf_eff


/-!
Examples.
* Degree-bounded quantifiers: the degree inequality comes first.
  For quantification over a tuple, the degree bound is the same
  on all components.
* Polynomial evaluation on a static input:
  ensure the codomain algebra structure has an `algebraMap` rule.
  Comes with `ℤ` and `ℚ` into wherever defined. Remember an
  arbitrary world does not have a ℚ-algebra structure! Use e.g.
  `transcribe` when transferring between characteristics.
-/

example : Can (ALL (w : World) (I : Type) [ERep I],
    finData I ⟶ₑ INPUT (n d : ℕ) (p : MvPolynomial I ℤ),
    desc w (∃ f : Fin n → MvPolynomial I w.K, (∀ i, (f i).totalDegree ≤ d) ∧
      ∀ x : I → w.K, aeval x p = ∑ i, eval x (f i))) := by acf_eff

example : Can (ALL (I : Type) [ERep I], finData I ⟶ₑ INPUT p : MvPolynomial I ℚ,
    desc World.complex (∃ x : I → ℂ, aeval x p = 0)) := by acf_eff

end Mv
end OAI.NumberTheory.Transcendence.ACF
