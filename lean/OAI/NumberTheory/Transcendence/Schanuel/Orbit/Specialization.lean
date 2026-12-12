module

public import OAI.NumberTheory.Transcendence.Schanuel.Orbit.Sheet
import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Root
import OAI.NumberTheory.Transcendence.Groups.Affine.Locus
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Finsupp.Encodable

/-!
# Analytic branch transport

Along an analytic sheet with algebraic fibers over independent base
points, these fibers are conjugate. We include any finite levels of
analytic lifts to the Kummer tower.

Argument: a Baire-generic point of the sheet has the fewest possible
relations over ℚ. Along independent base points dimension cannot drop;
their loci are therefore invariant. Use earlier affine geometry
(`Groups.Affine.Locus`) in coordinates.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Orbit

open MvPolynomial IntermediateField Metric Filter Topology Groups PolynomialGap

variable {m : ℕ} {ι : Type} [Fintype ι]

local notation "Base" => Fin m → ℂ

private lemma minimal {s : Set (Base)} (hs : IsOpen s) (hc : IsConnected s)
    {f : (Base) → ι → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (fun A ↦ f A i) s) :
    ∃ C ∈ s, ∀ P : MvPolynomial ι ℚ, aeval (f C) P = 0 →
      ∀ A ∈ s, aeval (f A) P = 0 := by
  let Z (P : MvPolynomial ι ℚ) := {A ∈ s | aeval (f A) P ≠ 0}
  have han (P : MvPolynomial ι ℚ) : AnalyticOnNhd ℂ (fun A => aeval (f A) P) s :=
    fun A hA => .aeval_mvPolynomial (fun i => hf i A hA) P
  have ho P : IsOpen (Z P) :=
    (han P).continuousOn.isOpen_inter_preimage hs isOpen_compl_singleton
  have : Countable (MvPolynomial ι ℚ) := AddMonoidAlgebra.coeffEquiv.injective.countable
  have hd : Dense (⋂ P, Z P ∪ (closure (Z P))ᶜ) :=
    dense_iInter_of_isOpen (fun P => (ho P).union isClosed_closure.isOpen_compl)
      (fun _ _ => by rw [closure_union]; exact (em _).imp_right (fun h => subset_closure h))
  obtain ⟨C, hC, h⟩ := hd.inter_open_nonempty s hs hc.nonempty
  refine ⟨C, hC, fun P hP A hA =>
    (han P).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc.2 hC ?_ hA⟩
  have hz := (Set.mem_iInter.mp h P).resolve_left (fun hz => hz.2 hP)
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz, hs.mem_nhds hC] with B hb hB
  by_contra ne
  exact hb (subset_closure ⟨hB, ne⟩)

private theorem conjugate {s : Set (Base)} (hs : IsOpen s) (hc : IsConnected s)
    (f : (Base) → ι → ℂ) (r : Fin m → ι)
    (hf : ∀ i, AnalyticOnNhd ℂ (fun A ↦ f A i) s)
    (hr : ∀ A ∈ s, f A ∘ r = A)
    (alg : ∀ A ∈ s, AlgebraicIndependent ℚ A → ∀ i,
      IsAlgebraic (adjoin ℚ (Set.range A)) (f A i))
    {a b} (ha : a ∈ s) (hb : b ∈ s) (ia : AlgebraicIndependent ℚ a)
    (ib : AlgebraicIndependent ℚ b) :
    ∃ σ : Gal(ℂ/ℚ), ∀ i, σ (f a i) = f b i := by
  obtain ⟨C, hC, h⟩ := minimal hs hc hf
  have ic : AlgebraicIndependent ℚ C := by
    rw [algebraicIndependent_iff]
    intro P hP
    apply algebraicIndependent_iff.mp ia P
    rw [← hr a ha, ← aeval_rename]
    apply h _ _ a ha
    rw [aeval_rename, hr C hC, hP]

  have dim (A) (hA : A ∈ s) (iA : AlgebraicIndependent ℚ A) :
      (zdim (zClosureOver ℚ {f A}) : Cardinal) = Cardinal.mk (Fin m) := by
    rw [← zInducing_id.trdeg_zClosureOver_singleton equivariantOver_id, ← bot_relDegree]
    apply relDegree_of_basis (ai_bot.mpr iA)
    · intro i
      rw [bot_sup_eq]
      exact le_acl _ (subset_adjoin _ _ ⟨r i, congrFun (hr A hA) i⟩)
    · rw [adjoinSet_bot, adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact mem_acl.mpr (alg A hA iA i)
  have loc (A) (hA : A ∈ s) (iA : AlgebraicIndependent ℚ A) :
      zClosureOver ℚ {f A} = zClosureOver ℚ {f C} :=
    zClosureOver_singleton_eq_of_zdim_le
      ((zInducing_id.mem_zClosureOver_iff_polynomial equivariantOver_id).mpr
        (fun P hP => h P (hP _ rfl) A hA))
      (Nat.cast_le.mp ((dim C hC ic).trans (dim A hA iA).symm).le)
  obtain ⟨σ, hs, e⟩ := zClosureOver_singleton_eq_iff.mp
    ((loc a ha ia).trans (loc b hb ib).symm)
  exact ⟨{ σ with commutes' := hs }, congrFun e⟩

variable {t : Type} [Fintype t] {x : t → ℂ} {idx : Fin m → t}
  {S : Family x idx} {n : ℕ}

local notation "a" => x ∘ idx

private lemma sheet_alg {A} (hA : A ∈ ball a (S.r n))
    (ai : AlgebraicIndependent ℚ A) (i) :
    IsAlgebraic (adjoin ℚ (Set.range A)) (S.w n A i) := by
  have h := ((S.sheet n).sizedRoot hA i).rank ai _ le_rfl
  have := Module.rank_lt_aleph0_iff.mp (h.trans_lt Cardinal.natCast_lt_aleph0)
  exact (isIntegral_iff.mp (Algebra.IsIntegral.isIntegral
    (AdjoinSimple.gen _ (S.w n A i)))).isAlgebraic

local notation "U" => ball a (S.r n)

public lemma analytic_slot (i : t) : AnalyticOnNhd ℂ (fun A => S.w n A i) U :=
  fun _ h => ((ContinuousLinearMap.proj i) : (t → ℂ) →L[ℂ] ℂ).analyticAt _
    |>.comp ((S.sheet n).analytic _ h)

open Complex

public theorem transport (L : (Base) → ι → ℂ) (y : ι → t)
    (han : ∀ i, AnalyticOnNhd ℂ (fun A => L A i) U)
    (ex : ∀ A ∈ U, ∀ i, exp (L A i) = S.w n A (y i))
    (d : ℕ) {A} (hA : A ∈ U) (ai : AlgebraicIndependent ℚ A) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (S.w n a i) = S.w n A i) ∧
      ∀ i, σ (exp (L a i / 2 ^ d)) = exp (L A i / 2 ^ d) := by
  let f B := Sum.elim (S.w n B) (fun i => exp (L B i / 2 ^ d))
  suffices ∃ σ : Gal(ℂ/ℚ), ∀ i, σ (f a i) = f A i by
    obtain ⟨σ, h⟩ := this
    exact ⟨σ, fun i => h (.inl i), fun i => h (.inr i)⟩
  refine conjugate isOpen_ball ((convex_ball ..).isConnected ⟨_, hA⟩) f
    (Sum.inl ∘ idx) ?_ (S.sheet n).base ?_
    (mem_ball_self (S.sheet n).radius) hA S.indep ai
  · rintro (i | i)
    · exact analytic_slot i
    · exact ((han i).div_const).cexp
  · rintro B hB iB (i | i)
    · exact sheet_alg hB iB i
    · apply IsAlgebraic.of_pow (by positivity : 0 < 2 ^ d)
      rw [show f B (.inr i) = exp _ from rfl, ← exp_nat_mul, Nat.cast_pow, Nat.cast_ofNat,
        mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num)), ex B hB]
      exact sheet_alg hB iB _

/-- Transport including finite-level exponential lifts. -/
public theorem SheetOrbit.transport {z y : Option ι → t} {R}
    (st : SheetOrbit S z y n R) (d : ℕ) {A}
    (hA : A ∈ U) (ai : AlgebraicIndependent ℚ A) :
    ∃ σ : Gal(ℂ/ℚ), (∀ i, σ (S.w n a i) = S.w n A i) ∧
      ∀ i, σ (exp (st.L a i / 2 ^ d)) = exp (st.L A i / 2 ^ d) :=
  Orbit.transport st.L y st.analytic (fun _ => st.exponential) d hA ai

end OAI.NumberTheory.Transcendence.Schanuel.Orbit
