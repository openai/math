module

public import OAI.NumberTheory.StrongArtin.Arithmetic.Place
public import OAI.NumberTheory.StrongArtin.Arithmetic.Local.Value
public import Mathlib.Analysis.AbsoluteValue.Equivalence
import OAI.Algebra.Order.MultiplicationBounds

/-! # Local bases and weak approximation

An absolute basis of K becomes a basis of the product of the completions above p,
dual basis compatible with the sum trace. As consequences we obtain weak approximation
and (at almost all places) self-duality of the integers.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


open Function
open scoped Classical

namespace OAI.NumberTheory.StrongArtin

open Filter Topology Module

namespace NF

variable {ι : Type} [Fintype ι] {K : NF}

abbrev AtSpot (K : NF) (p : Spot) := (v : Place K p) → v.loc

variable (b : Basis ι ℚ K) (p : Spot)

def spotEmb (K : NF) (p : Spot) : K →ₐ[ℚ] K.AtSpot p :=
  AlgHom.pi (fun v => v.emb)

lemma finrank_atSpot : finrank p.base (K.AtSpot p) = K.deg := by
  unfold AtSpot
  rw [ Module.finrank_pi_fintype]
  exact Place.sum_degree _ _


section
variable [DecidableEq ι]

def spotCoord (i : ι) : K.AtSpot p →ₗ[p.base] p.base where
  toFun x := ∑ v : Place K p, Algebra.trace p.base _ (v.emb (b.traceDual i) * x v)
  map_add' := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by simp [Finset.mul_sum]

lemma spotCoord_emb (i j : ι) :
    spotCoord b p i (K.spotEmb p (b j)) = if j = i then 1 else 0 := by
  have h := Place.absTrace (b.traceDual i * b j) p
  rw [Basis.trace_traceDual_mul] at h
  simp_rw [map_mul] at h
  exact h.symm.trans (by split <;> simp)


end
def spotBasis : Basis ι p.base (K.AtSpot p) :=
  have hli : LinearIndependent p.base (fun i => K.spotEmb p (b i)) :=
    LinearIndependent.of_pairwise_dual_eq_zero_one _ (spotCoord b p)
      (fun _ _ h => (spotCoord_emb ..).trans (ite_eq_right (Ne.symm h)))
      (fun _ => by rw [spotCoord_emb, ite_eq_left rfl])
  haveI := b.index_nonempty
  Basis.mk hli (hli.span_eq_top_of_card_eq_finrank (by
    rw [finrank_atSpot, deg, finrank_eq_card_basis b])).ge


lemma spotBasis_apply (i) :
    spotBasis b p i = K.spotEmb p (b i) := by
  simp [spotBasis]

lemma spotBasis_repr [DecidableEq ι] (x) (i) :
    (spotBasis b p).repr x i = ∑ v : Place K p,
      Algebra.trace p.base _ (v.emb (b.traceDual i) * x v) := by
  have h : (spotBasis b p).coord i = spotCoord b p i :=
    (spotBasis b p).ext fun j => by
      rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply,
        spotBasis_apply, spotCoord_emb]
  exact DFunLike.congr_fun h x

lemma spotBasis_repr_single [DecidableEq ι] (v : Place K p) (x : v.loc) (i) :
    (spotBasis b p).repr (Pi.single v x) i =
      Algebra.trace p.base _ (v.emb (b.traceDual i) * x) := by
  rw [spotBasis_repr, Fintype.sum_eq_single v]
  · simp
  · intro w h
    rw [Pi.single_eq_of_ne h, mul_zero, map_zero]


open IsUltrametricDist

private lemma norm_trace {q : Nat.Primes} (F : Local (.fin q)) (x : F) :
    ‖Algebra.trace (Spot.fin q).base _ x‖ ≤ ‖x‖ := by
  rw [← norm_algebraMap' (Spot.fin q).bar, trace_eq_sum_embeddings]
  exact norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun i _ => (Local.norm_map i x).le)

lemma eventually_trace_selfdual (K : NF) :
    ∀ᶠ v : FinitePlaces K in cofinite, ∀ x : v.loc,
      ‖x‖ ≤ 1 ↔ ∀ y : v.loc, ‖y‖ ≤ 1 →
        ‖Algebra.trace (Spot.fin v.1).base _ (y * x)‖ ≤ 1 := by
  let b := Module.finBasis ℚ K
  filter_upwards [eventually_all.mpr (fun i => eventually_integral (b i)),
    eventually_all.mpr (fun i => eventually_integral (b.traceDual i))]
  rintro ⟨q,v⟩ hb hd x
  refine ⟨fun hx y hy => (norm_trace _ _).trans (by
    rw [norm_mul]; exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right hy (norm_nonneg _) hx), fun h => ?_⟩
  have hsum := congrFun ((spotBasis b (.fin q)).sum_repr (Pi.single v x)) v
  rw [Finset.sum_apply, Pi.single_eq_same] at hsum
  rw [← hsum]
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [Pi.smul_apply, norm_smul, spotBasis_repr_single, spotBasis_apply]
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (h _ (hd i)) (norm_nonneg _) (hb i)

end NF

namespace Spot


private def av (p : Spot) : AbsoluteValue ℚ ℝ :=
  (NormedField.toAbsoluteValue p.base).comp (algebraMap ℚ p.base).injective

private lemma av_nat (p : Spot) (n : ℕ) :
    p.av n = ‖(n : p.base)‖ :=
  congrArg (‖·‖) (map_natCast (algebraMap ℚ p.base) n)

private lemma av_nontrivial : ∀ p : Spot, p.av.IsNontrivial
  | .fin p => ⟨p.val, Nat.cast_ne_zero.mpr p.prop.ne_zero,
      by rw [av_nat]; exact Padic.norm_p_lt_one.ne⟩
  | .inf => ⟨(2 : ℕ), by norm_num, by rw [av_nat]; change ‖((2 : ℕ) : ℝ)‖ ≠ _; norm_num⟩

private lemma av_distinct {p q : Spot} (h : p.av.IsEquiv q.av) : p = q := by
  have key (ℓ : Nat.Primes) (v : Spot) (h : (fin ℓ).av.IsEquiv v.av) : fin ℓ = v := by
    have hlt := AbsoluteValue.isEquiv_iff_lt_one_iff.mp h ℓ.val
    rw [av_nat,av_nat] at hlt
    have hv := hlt.mp Padic.norm_p_lt_one
    cases v with
    | fin p =>
        congr 1; apply Subtype.ext; by_contra hne
        exact hv.ne (Padic.norm_natCast_eq_one_iff.mpr
          ((Nat.coprime_primes p.prop ℓ.prop).mpr (Ne.symm hne)))
    | inf =>
        change ‖(ℓ.val : ℝ)‖ < 1 at hv
        rw [Real.norm_natCast] at hv
        exact (hv.not_ge (by exact_mod_cast ℓ.prop.one_lt.le)).elim
  cases p <;> cases q <;> first | exact key _ _ h | exact (key _ _ h.symm).symm | rfl

lemma denseRange_rat_base :
    DenseRange (fun x p => algebraMap ℚ (base p) x) := by
  intro y
  rw [mem_closure_iff]
  intro V hV hy
  obtain ⟨s,U,hU,hsub⟩ := isOpen_pi_iff.mp hV y hy
  let f (i : s) : WithAbs i.val.av →+* i.val.base :=
    (algebraMap ℚ _).comp (WithAbs.equiv i.val.av).toRingHom
  have hd (i : s) : DenseRange (f i) :=
    i.val.dense_base.mono (by rintro _ ⟨x,rfl⟩; exact ⟨(WithAbs.equiv _).symm x,rfl⟩)
  have hc (i : s) : Continuous (f i) :=
    (AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)).continuous
  have h : DenseRange (fun x (i : s) => algebraMap ℚ i.val.base x) :=
    (DenseRange.piMap hd).comp
      (AbsoluteValue.denseRange_algebraMap_pi (fun i : s => av_nontrivial i.val)
        (fun _ _ h e => h (Subtype.ext (av_distinct e))))
      (.piMap hc)
  obtain ⟨x,hx⟩ := h.exists_mem_open
    (isOpen_set_pi Set.finite_univ (fun (i : s) _ => (hU _ i.property).1))
    ⟨_,fun i _ => (hU _ i.property).2⟩
  exact ⟨_,hsub (fun i hi => hx ⟨i,hi⟩ trivial),x,rfl⟩

end Spot

namespace NF

lemma weak_approximation (K : NF) :
    DenseRange (fun x (v : Places K) => v.emb x) := by
  let f : K →+ ((v : Places K) → v.loc) :=
    ⟨⟨fun x v => v.emb x, funext fun _ => map_zero _⟩, fun x y => funext fun _ => map_add _ _ _⟩
  let T := f.range.topologicalClosure
  have h (x : K) (c : ∀ p : Spot, p.base) : (fun v : Places K => c v.1 • v.emb x) ∈ T :=
    Spot.denseRange_rat_base.induction_on c
      (isClosed_closure.preimage (continuous_pi fun v =>
        (continuous_apply _).smul continuous_const))
      (fun r => subset_closure ⟨r • x, funext fun v =>
        (map_smul v.emb.toLinearMap r x).trans (algebraMap_smul _ _ _).symm⟩)
  let b := Module.finBasis ℚ K
  intro y
  change y ∈ T
  let c i p := (spotBasis b p).repr (fun v => y ⟨p,v⟩) i
  have he : ∑ i, (fun v : Places K => c i v.1 • v.emb (b i)) = y := by
    funext ⟨p,v⟩
    have := congrFun ((spotBasis b p).sum_repr (fun w => y ⟨p,w⟩)) v
    simp only [Finset.sum_apply, spotBasis_apply] at this ⊢
    exact this
  exact he ▸ T.sum_mem fun i _ => h (b i) (c i)

lemma weak_approximation_units (K : NF) :
    DenseRange (fun x : Kˣ => fun v : Places K => Units.map v.emb.toMonoidHom x) := by
  let f : ((v : Places K) → v.locˣ) → ((v : Places K) → v.loc) :=
    Pi.map fun _ => Units.val
  have hf : IsEmbedding f := .piMap fun _ => Units.isEmbedding_val₀
  intro y
  rw [hf.isInducing.closure_eq_preimage_closure_image,
    Set.mem_preimage, mem_closure_iff]
  intro U hU hy
  let v : Places K := ⟨.inf, Classical.ofNonempty⟩
  obtain ⟨x,hx,hne⟩ := (weak_approximation K).exists_mem_open
    (hU.inter (isOpen_ne_fun (continuous_apply v) continuous_const))
    ⟨_,hy,(y v).ne_zero⟩
  exact ⟨_,hx,_,⟨Units.mk0 x ((map_ne_zero v.emb).mp hne),rfl⟩,rfl⟩

end NF
end OAI.NumberTheory.StrongArtin
