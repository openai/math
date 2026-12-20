module
public import OAI.NumberTheory.ShaFiniteness.Green.Height
public import OAI.NumberTheory.ShaFiniteness.Section.Split
public import OAI.NumberTheory.ShaFiniteness.Section.Operations

/-!
# Balancing constants

The metric of a split section is the product of shifted deltas,
times a factor depending only on the world. For an algebraic section,
the sum of the logs of these factors is the total height of the roots.
In particular we deduce a normalized distribution relation for delta.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real

variable {E : Geo} {m d : ℕ} {f : Pt → ℂ} {P : Pt}

lemma Covariant.mem_of_defined {K : Amb}
    (h : Covariant (fun g => E.auto g) K f)
    (hp : P ∈ Defined E K) : f P ∈ K :=
  mem_iff_fixed.mpr fun g hg => (h g hg P).symm.trans (congrArg f (hp g hg))

lemma Sects.algebraic_zero (hf : f ∈ Sects E m d) (hne : f ≠ 0)
    (ha : Covariant (fun g => E.auto g) alg f) (hz : f P = 0) :
    P ∈ Algebraic E :=
  algebraic_of_finite_orbit (Sects.finite_zeros hf hne) (fun g hg => by
    change f _ = 0
    rw [ha g hg,hz,map_zero])

lemma exists_tors_avoiding {s : Set Pt} (hs : s.Finite) :
    ∃ P, IsOfFinAddOrder P ∧ P ∉ s := by
  classical
  let := hs.fintype
  let n := Fintype.card s + 1
  by_contra! h
  have hv (t : Grid n) : t.val ∈ s :=
    h _ (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n,Nat.succ_pos _,t.val_killed⟩)
  have hl := Fintype.card_le_of_injective (fun t => (⟨_,hv t⟩ : s))
    (fun _ _ h => Subtype.ext (congrArg (fun x : s => x.val) h))
  rw [Grid.card] at hl
  exact (Nat.lt_succ_self _).not_ge ((Nat.le_self_pow (by decide) n).trans hl)

variable {ι : Type*} [Fintype ι] {R : ι → Pt}

lemma SplitS.algebraic (h : SplitS E m d f R)
    (ha : Covariant (fun g => E.auto g) alg f) (i) :
    R i ∈ Algebraic E :=
  Sects.algebraic_zero h.mem h.ne ha (h.zero i)

lemma SplitS.balance (h : SplitS E m d f R)
    (ha : Covariant (fun g => E.auto g) alg f) :
    ∃ C, WFinite C ∧ asum C = ∑ i, height E (R i) ∧
      ∀ w P, feeS E m d w f P =
        exp (C w) * ∏ i, E.delta w (P - R i) := by
  obtain ⟨Q,hQ,hn⟩ := exists_tors_avoiding (Set.finite_range R)
  have halg := algebraic_of_tors E hQ
  have hsub (i) := (Algebraic E).sub_mem halg (h.algebraic ha i)
  let C (w : World) :=
    log (w.v (f Q)) + d * log (green E w (m • Q)) -
      ∑ i, log (green E w (Q - R i))
  refine ⟨C, ((WFinite.log_v (ha.mem_of_defined halg)).add
    ((WFinite.log_green ((Algebraic E).nsmul_mem halg m)).const_mul _)).sub
    (WFinite.sum fun i _ => WFinite.log_green (hsub i)), ?_, fun w P => ?_⟩
  · have hg (X) : asum (fun w => log (green E w X)) = -height E X := by simp [height]
    unfold C
    rw [asum_sub,asum_add,asum_const_mul,asum_log_v (ha.mem_of_defined halg),
      hg,height_tors E hQ.nsmul,neg_zero,mul_zero,add_zero,zero_sub]
    rw [asum_sum _ (fun i w => log (green E w (Q - R i))),←Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hg,neg_neg,sub_eq_add_neg,add_comm,
      height_add_tors ((Algebraic E).neg_mem (h.algebraic ha i)) hQ,height_neg]
  · obtain ⟨c,hc,e⟩ := h.factor w
    rw [e P]
    congr 1
    have hv := w.v.pos ((h.eq_zero Q).not.mpr hn)
    have hprod : 0 < ∏ i, green E w (Q - R i) :=
      Finset.prod_pos fun _ _ => green_pos ..
    unfold C
    rw [exp_sub,exp_add,exp_log hv,exp_nat_mul,exp_log (green_pos ..),
      ← log_prod (fun _ _ => (green_pos ..).ne'),exp_log hprod,
      eq_div_iff hprod.ne', ← feeS,e]
    congr 1
    refine Finset.prod_congr rfl fun i _ => green_of_ne E w ?_
    exact sub_ne_zero.mpr (fun h => hn ⟨i,h.symm⟩)

lemma split_sigmaS (E : Geo) (m : ℕ) [NeZero m] :
    SplitS E m 1 (fun P => sigmaS (m • P)) (fun t : Grid m => t.val) where
  mem := by simpa using Sects.pull (Sects_sigmaS E) m
  card := by simp [Grid.card]
  inj := Subtype.val_injective
  zero t := by simp [sigmaS,t.val_killed]
  ne := by
    obtain ⟨P,hP⟩ := (Set.finite_range (fun t : Grid m => t.val)).exists_notMem
    have hp : m • P ≠ 0 := fun h => hP ⟨⟨P, h⟩, rfl⟩
    exact ne_of_apply_ne (· P) (by simp [sigmaS,hp])

lemma delta_distribution (E : Geo) (k : ℕ) [NeZero k] :
    ∃ D, WFinite D ∧ asum D = 0 ∧
      ∀ w P, E.delta w (k • P) = exp (D w) * ∏ t : Grid k, E.delta w (P - t.val) := by
  have ha : Covariant (fun g => E.auto g) alg (fun P => sigmaS (k • P)) :=
    fun g hg P => by dsimp only; rw [← map_nsmul]; exact covariant_sigmaS E _ _ hg _
  obtain ⟨D,hf,hs,e⟩ := (split_sigmaS E k).balance ha
  refine ⟨D,hf,hs.trans (Finset.sum_eq_zero fun t _ => height_grid E t.property),
    fun w P => ?_⟩
  rw [← e, ← feeS_sigmaS, feeS,feeS,one_smul]

end OAI.NumberTheory.ShaFiniteness
