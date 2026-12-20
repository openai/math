module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Valuation.ValuationSubring

noncomputable section

namespace SAV.Trap

open Polynomial

section V

variable {K : Type*} [Field K] [IsAlgClosed K]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- A trivial-valuation subfield can be enlarged to represent all residues. -/
private theorem representatives (v : Valuation K Γ) (F : Subfield K)
    (hF : ∀ x ∈ F, x ≠ 0 → v x = 1) :
    ∃ E : Subfield K, F ≤ E ∧ (∀ x ∈ E, x ≠ 0 → v x = 1) ∧
      ∀ x, v x ≤ 1 → ∃ y ∈ E, v (x - y) < 1 := by
  obtain ⟨E, hFE, hE, hm⟩ := zorn_le_nonempty₀
    {E : Subfield K | ∀ x ∈ E, x ≠ 0 → v x = 1} (by
      intro c hc hc' y hy
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      refine ⟨⨆ i : c, i.val, ?_, fun z hz => le_iSup (fun i : c => i.val) ⟨z, hz⟩⟩
      intro x hx
      obtain ⟨i, hi⟩ := (Subfield.mem_iSup_of_directed hc'.directedOn.directed_val).mp hx
      exact hc i.property x hi) F hF
  change ∀ x ∈ E, x ≠ 0 → v x = 1 at hE
  refine ⟨E, hFE, hE, ?_⟩
  have maximal (L : IntermediateField E K) (h : ∀ x ∈ L, x ≠ 0 → v x = 1) :
      L.toSubfield ≤ E := hm h fun x hx => L.algebraMap_mem ⟨x, hx⟩
  have acl : (algebraicClosure E K).toSubfield ≤ E := by
    apply maximal
    have : v.IsTrivialOn E := ⟨fun a ha => hE _ a.property (by simpa using ha)⟩
    intro x hx hx0
    by_contra he
    exact v.transcendental_of_ne_one E x hx0 he (mem_algebraicClosure_iff.mp hx)
  intro x hx
  by_contra! h
  have hall (p : E[X]) (hp : p ≠ 0) : v (aeval x p) = 1 := by
    let P := p.map (algebraMap E K)
    have hP : P ≠ 0 := by simpa [P]
    rw [← eval_map_algebraMap]
    rw [(IsAlgClosed.splits P).eval_eq_prod_roots, map_mul]
    have lead : v P.leadingCoeff = 1 := by
      refine hE _ ?_ (leadingCoeff_ne_zero.mpr hP)
      rw [show P.leadingCoeff = _ from leadingCoeff_map_of_injective
        (algebraMap E K).injective p]
      exact p.leadingCoeff.property
    rw [lead, one_mul, map_multiset_prod]
    apply Multiset.prod_eq_one
    simp only [Multiset.mem_map]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have haE : a ∈ E := by
      apply acl
      apply mem_algebraicClosure_iff.mpr
      refine ⟨p, hp, ?_⟩
      rw [← eval_map_algebraMap]
      exact (mem_roots hP).mp ha
    apply le_antisymm (v.map_sub_le hx _) (h _ haE)
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact (hE a haE ha0).le
  have adj : (IntermediateField.adjoin E {x}).toSubfield ≤ E := by
    apply maximal
    intro z hz hz0
    rcases (IntermediateField.mem_adjoin_simple_iff E z).mp hz with ⟨p, q, rfl⟩
    have hp : p ≠ 0 := by rintro rfl; simp at hz0
    have hq : q ≠ 0 := by rintro rfl; simp at hz0
    rw [map_div₀, hall p hp, hall q hq, div_one]
  simpa using h x (adj (IntermediateField.mem_adjoin_simple_self E x))

end V

open Filter

variable {K : Type*} [Field K]

private theorem germClosed [IsAlgClosed K] {ι : Type*} (l : Ultrafilter ι) :
    IsAlgClosed (Germ (l : Filter ι) K) := by
  let q : (ι → K) →+* Germ (l : Filter ι) K := Germ.coeRingHom _
  apply IsAlgClosed.of_exists_root
  intro p hp h
  have hq : Function.Surjective q := fun y => by
    induction y using Germ.inductionOn
    exact ⟨_, rfl⟩
  obtain ⟨P, hP, hd, hm⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts p).mpr (map_surjective q hq p)) hp
  let e (i : ι) := Pi.evalRingHom (fun _ => K) i
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (e i)) (by
    rw [hm.degree_map, hd]
    exact h.degree_pos.ne')
  have h0 : P.eval x = 0 := by
    funext i
    change e i (P.eval x) = 0
    rw [← eval_map_apply]
    exact hx i
  exact ⟨q x, by rw [← hP, eval_map_apply, h0, map_zero]⟩

section

variable {ι : Type*} (l : Ultrafilter ι) (v : ι → AbsoluteValue K ℝ)

private def bounded (x : Germ (l : Filter ι) K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ Germ.LiftRel (fun y i => v i y ≤ C) x (Germ.ofFun id)

private theorem bounded_def (x : ι → K) :
    bounded l v x ↔ ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in (l : Filter ι), v i (x i) ≤ C := Iff.rfl

private def boundedRing : ValuationSubring (Germ (l : Filter ι) K) where
  carrier := setOf (bounded l v)
  mul_mem' := by
    intro x y
    induction x, y using Germ.inductionOn₂ with | _ x y =>
    change bounded l v x → bounded l v y → bounded l v (Germ.ofFun (x * y))
    rw [bounded_def, bounded_def, bounded_def]
    rintro ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
    refine ⟨C * D, mul_pos hC hD, ?_⟩
    filter_upwards [hx, hy] with i hx hy
    exact le_trans (map_mul _ _ _).le (mul_le_mul hx hy ((v i).nonneg _) hC.le)
  add_mem' := by
    intro x y
    induction x, y using Germ.inductionOn₂ with | _ x y =>
    change bounded l v x → bounded l v y → bounded l v (Germ.ofFun (x + y))
    rw [bounded_def, bounded_def, bounded_def]
    rintro ⟨C, hC, hx⟩ ⟨D, hD, hy⟩
    refine ⟨C + D, add_pos hC hD, ?_⟩
    filter_upwards [hx, hy] with i hx hy
    exact ((v i).add_le _ _).trans (add_le_add hx hy)
  zero_mem' := (bounded_def l v (fun _ => 0)).mpr ⟨1, one_pos, by simp⟩
  one_mem' := (bounded_def l v (fun _ => 1)).mpr ⟨1, one_pos, by simp⟩
  neg_mem' := by
    intro x
    induction x using Germ.inductionOn with | _ x =>
    change bounded l v x → bounded l v (Germ.ofFun (-x))
    simp only [bounded_def, Pi.neg_apply, AbsoluteValue.map_neg, imp_self]
  mem_or_inv_mem' := by
    intro x
    induction x using Germ.inductionOn with | _ x =>
    change bounded l v x ∨ bounded l v (Germ.ofFun (x⁻¹))
    rw [bounded_def, bounded_def]
    by_cases h : ∀ᶠ i in (l : Filter ι), v i (x i) ≤ 1
    · exact Or.inl ⟨1, one_pos, h⟩
    refine Or.inr ⟨1, one_pos, ?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi
    rw [Pi.inv_apply, map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_ge hi)

private theorem small_def (x : ι → K) :
    (boundedRing l v).valuation (Germ.ofFun x) < 1 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in (l : Filter ι), v i (x i) < ε := by
  by_cases hx : (Germ.ofFun x : Germ (l : Filter ι) K) = 0
  · rw [hx, map_zero]
    refine ⟨fun _ ε hε => ?_, fun _ => zero_lt_one⟩
    have : x =ᶠ[(l : Filter ι)] 0 := Germ.coe_eq.mp hx
    filter_upwards [this] with i hi
    simpa [hi]
  have hn : ∀ᶠ i in (l : Filter ι), x i ≠ 0 :=
    Ultrafilter.eventually_not.mpr fun h => hx (Germ.coe_eq.mpr (show x =ᶠ[_] 0 from h))
  rw [Valuation.val_lt_one_iff _ hx, ← not_le, ValuationSubring.valuation_le_one_iff]
  change ¬ bounded l v (Germ.ofFun (fun i => (x i)⁻¹)) ↔ _
  rw [bounded_def]
  constructor
  · intro h ε hε
    by_contra! h'
    apply h
    refine ⟨ε⁻¹, inv_pos.mpr hε, ?_⟩
    filter_upwards [h'] with i hi
    rw [map_inv₀]
    exact inv_anti₀ hε hi
  · rintro h ⟨ε, hε, hbad⟩
    obtain ⟨i, hi, hsmall, hbig⟩ := (hn.and ((h _ (inv_pos.mpr hε)).and hbad)).exists
    rw [map_inv₀] at hbig
    exact hsmall.not_ge ((inv_le_comm₀ ((v i).pos hi) hε).mp hbig)

end

open MvPolynomial

private theorem lift_small {Γ σ L : Type*} [LinearOrderedCommGroupWithZero Γ] [Field L]
    [IsAlgClosed K]
    (v : Valuation K Γ) (c : L →+* K) (hc : ∀ x, v (c x) ≤ 1)
    (x : σ → K) (hx : ∀ i, v (x i) ≤ 1) :
    ∃ y : σ → K, (∀ i, v (x i - y i) < 1) ∧
      ∀ p : MvPolynomial σ L, v (eval₂Hom c x p) < 1 → eval₂Hom c y p = 0 := by
  obtain ⟨E, hcE, hE, hres⟩ := representatives v c.fieldRange (by
    rintro _ ⟨z, rfl⟩ hz
    refine le_antisymm (hc z) ?_
    by_contra! he
    have := (Valuation.val_lt_one_iff _ hz).mp he
    exact this.not_ge (by simpa using hc z⁻¹))
  choose y hy hxy using fun i => hres (x i) (hx i)
  have key (p : MvPolynomial σ L) :
      eval₂Hom c y p ∈ E ∧ v (eval₂Hom c x p - eval₂Hom c y p) < 1 := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      simp only [eval₂Hom_C]
      exact ⟨hcE ⟨_, rfl⟩, by simp⟩
    | add p q hp hq =>
      rw [map_add, map_add, add_sub_add_comm]
      exact ⟨E.add_mem hp.1 hq.1, v.map_add_lt hp.2 hq.2⟩
    | mul_X p i hp =>
      rw [map_mul, map_mul, eval₂Hom_X', eval₂Hom_X']
      refine ⟨E.mul_mem hp.1 (hy i), ?_⟩
      rw [← sub_add_sub_cancel (eval₂Hom c x p * x i) (eval₂Hom c y p * x i), ← sub_mul, ← mul_sub]
      apply v.map_add_lt
      · rw [map_mul]
        exact (mul_le_of_le_one_right zero_le (hx i)).trans_lt hp.2
      · by_cases he : eval₂Hom c y p = 0
        · simp [he]
        rw [map_mul, hE _ hp.1 he, one_mul]
        exact hxy i
  refine ⟨y, hxy, fun p hp => ?_⟩
  have h := v.map_sub_lt hp (key p).2
  rw [sub_sub_cancel] at h
  by_contra he
  exact h.ne (hE _ (key p).1 he)

/-- Uniform qualitative approximation by zeros, over an algebraically closed field
equipped with an arbitrary family of absolute values for which the coefficient field is
pointwise bounded. For points in the unit box, being a sufficiently good approximate zero
of a fixed finite polynomial system implies being close to an exact zero. In particular
we can use this with all extensions of all normalized nonarchimedean absolute values on a fixed
number field. -/
public theorem approx_zero [IsAlgClosed K] {L ι σ τ : Type*} [Field L] [Finite σ] [Finite τ]
    (c : L →+* K) (v : ι → AbsoluteValue K ℝ)
    (hc : ∀ a, ∃ C, ∀ i, v i (c a) ≤ C)
    (p : τ → MvPolynomial σ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (x : σ → K), (∀ j, v i (x j) ≤ 1) →
      (∀ k, v i (eval₂Hom c x (p k)) < δ) →
      ∃ y : σ → K, (∀ j, v i (x j - y j) < ε) ∧ ∀ k, eval₂Hom c y (p k) = 0 := by
  by_contra! counter
  let I := Set.Ioi (0 : ℝ)
  let l : Ultrafilter I := Ultrafilter.of atBot
  choose i x bx hx bad using fun d : I => counter d d.property
  let w := v ∘ i
  let G := Germ (l : Filter I) K
  have : IsAlgClosed G := germClosed l
  let q : (I → K) →+* G := Germ.coeRingHom _
  let c' := (Pi.constRingHom I K).comp c
  let c'' := q.comp c'
  have ev (z : I → σ → K) (p : MvPolynomial σ L) :
      q (fun d => eval₂Hom c (z d) p) = eval₂Hom c'' (q ∘ Function.swap z) p := by
    have : eval₂Hom c' (Function.swap z) p = fun d => eval₂Hom c (z d) p := by
      funext d
      exact map_eval₂Hom c' (Function.swap z) (Pi.evalRingHom (fun _ => K) d) _
    rw [← this]
    exact map_eval₂Hom ..
  let val := (boundedRing l w).valuation
  obtain ⟨y, hy, hy'⟩ := lift_small val c'' (by
    intro a
    apply (ValuationSubring.valuation_le_one_iff _ _).mpr
    obtain ⟨C, hC⟩ := hc a
    refine (bounded_def l w (c' a)).mpr ⟨max 1 C, lt_max_of_lt_left one_pos, ?_⟩
    exact Eventually.of_forall fun d => (hC (i d)).trans (le_max_right ..))
    (q ∘ Function.swap x) (by
      intro j
      apply (ValuationSubring.valuation_le_one_iff _ _).mpr
      exact (bounded_def l w (Function.swap x j)).mpr
        ⟨1, one_pos, Eventually.of_forall fun d => bx d j⟩)
  have hq : Function.Surjective q := fun y => by
    induction y using Germ.inductionOn
    exact ⟨_, rfl⟩
  choose z hz using fun j => hq (y j)
  obtain rfl : q ∘ z = y := funext hz
  have near : ∀ᶠ d in (l : Filter I), ∀ j, w d (x d j - z j d) < ε :=
    eventually_all.mpr fun j =>
      (small_def l w (fun d => x d j - z j d)).mp (hy j) ε hε
  have exact_sol : ∀ᶠ d in (l : Filter I), ∀ k,
      eval₂Hom c (Function.swap z d) (p k) = 0 := by
    apply eventually_all.mpr
    intro k
    have he : q (fun d => eval₂Hom c (Function.swap z d) (p k)) = q 0 := by
      rw [map_zero, ev]
      apply hy'
      rw [← ev]
      apply (small_def l w _).mpr
      intro a ha
      have : ∀ᶠ d in (l : Filter I), (d : I).val ≤ a :=
        (eventually_le_atBot (⟨a, ha⟩ : I)).filter_mono (Ultrafilter.of_le _)
      exact this.mono fun d hd => (hx d k).trans_le hd
    exact Germ.coe_eq.mp he
  obtain ⟨d, hd, hd'⟩ := (near.and exact_sol).exists
  obtain ⟨k, hk⟩ := bad d _ hd
  exact hk (hd' k)

end SAV.Trap
