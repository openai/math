module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

/-!
# Independent infinitesimal depths

A family of value points with depths tending to zero, but not lying on any fixed
rational hyperplane, specializes at the coarse stage to an algebraically independent tuple.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Filter Topology Wall
open scoped Wall.Ultra

variable {I ι : Type} [Fintype ι]
  {U : UFrame I} {G : Ground} {F : FieldOver G} (T : TwoStage F U)

/-! ## Hierarchical bands -/

/-- Depth bands if scale is tiny. -/
def band (N : ι ↪ ℕ) (scale : ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun i => Set.Ioo (scale ^ (N i+1)) (2 * scale ^ (N i+1))

lemma band_open (N : ι ↪ ℕ) (scale : ℝ) : IsOpen (band N scale) :=
  isOpen_set_pi (Set.toFinite _) fun _ _ => isOpen_Ioo

omit [Fintype ι] in
lemma band_nonempty (N : ι ↪ ℕ) {s : ℝ} (hs : 0 < s) : (band N s).Nonempty := by
  apply Set.pi_nonempty_iff.mpr
  intro i
  simp only [Set.mem_univ,true_implies]
  exact Set.nonempty_Ioo.mpr (lt_two_mul_self (pow_pos hs _))

variable {N : ι ↪ ℕ} {s : I → ℝ} {d : I → ι → ℝ}

omit [Fintype ι] in
lemma band_tendsto_zero (hs : Tendsto s U.f (𝓝[>] 0))
    (hd : ∀ᶠ i in U.f, d i ∈ band N (s i)) (j : ι) :
    Tendsto (d · j) U.f (𝓝 0) := by
  have h₁ : Tendsto (fun i => s i ^ (N j + 1)) U.f (𝓝 0) := by
    simpa using (hs.mono_right nhdsWithin_le_nhds).pow (N j + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁
    (show Tendsto (fun i => 2 * s i ^ (N j + 1)) _ _ from by simpa using h₁.const_mul 2) ?_ ?_
  · exact hd.mono fun _ h => (h _ (Set.mem_univ _)).1.le
  · exact hd.mono fun _ h => (h _ (Set.mem_univ _)).2.le

omit [Fintype ι] in
lemma band_ratio (hs : Tendsto s U.f (𝓝[>] 0))
    (hd : ∀ᶠ i in U.f, d i ∈ band N (s i)) {j k : ι} (h : N j < N k) :
    Tendsto (fun i => d i k / d i j) U.f (𝓝 0) := by
  have he : ∀ᶠ i in U.f, d i k / d i j ∈ Set.Icc (0:ℝ) (2 * s i) := by
    filter_upwards [hd,hs.eventually self_mem_nhdsWithin,
        hs.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one))] with i hi hp h1
    change 0 < s i at hp
    have hj := hi j (Set.mem_univ _)
    have hk := hi k (Set.mem_univ _)
    have hj' := (pow_pos hp _).trans hj.1
    refine ⟨div_nonneg ((pow_pos hp _).trans hk.1).le hj'.le,(div_le_iff₀ hj').mpr ?_⟩
    calc
      _ ≤ 2 * s i ^ ((N j+1)+1) :=
        hk.2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le h1 (by omega))
          (by norm_num))
      _ ≤ _ := by rw [pow_succ',← mul_assoc]; gcongr; exact hj.1.le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i => 2 * s i) _ _ from by
      simpa using (hs.mono_right nhdsWithin_le_nhds).const_mul 2)
    (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)


lemma band_ne_zero (hs : Tendsto s U.f (𝓝[>] 0))
    (hd : ∀ᶠ i in U.f, d i ∈ band N (s i)) {L : ι → ℝ} (h : ∃ j, L j ≠ 0) :
    ∀ᶠ i in U.f, (∑ j, L j * d i j) ≠ 0 := by
  classical
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image (Finset.univ.filter (L · ≠ 0)) N
    (by simpa [Finset.Nonempty] using h)
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj hm
  have hne : ∀ᶠ i in U.f, d i j ≠ 0 := by
    filter_upwards [hd, hs.eventually self_mem_nhdsWithin] with i hi hp
    exact ((pow_pos hp _).trans (hi j (Set.mem_univ _)).1).ne'
  have tend : Tendsto (fun i => (∑ k, L k * d i k) / d i j) U.f (𝓝 (L j)) := by
    rw [show L j = ∑ k, if k=j then L j else 0 by simp]
    simp_rw [Finset.sum_div, mul_div_assoc]
    apply tendsto_finsetSum
    intro k _
    split
    next e =>
      subst k
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hne] with i hi
      rw [div_self hi,mul_one]
    next e =>
      rcases eq_or_ne (L k) 0 with h|h
      · simp [h]
      · simpa using (band_ratio hs hd
          (lt_of_le_of_ne (hm k h) (N.injective.ne (Ne.symm e)))).const_mul (L k)
  filter_upwards [tend.eventually (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds hj)]
    with i hi using fun he => hi (by simp [he])

open MvPolynomial
lemma band_aeval_big (hs : Tendsto s U.f (𝓝[>] 0))
    (hd : ∀ᶠ i in U.f, d i ∈ band N (s i)) {x : I → ι → F.K}
    (hx : ∀ᶠ i in U.f, ∀ j, ‖x i j‖ = Real.exp (-d i j))
    {p : MvPolynomial ι G.k} (hp : p ≠ 0) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in U.f, c < ‖aeval (x i) p‖ := by
  let term (i : I) (n : ι →₀ ℕ) :=
    algebraMap G.k F.K (p.coeff n) * ∏ j, x i j ^ n j
  let L (n : ι →₀ ℕ) i := ∑ j, n j * d i j
  have size : ∀ᶠ i in U.f, ∀ n ∈ p.support, ‖term i n‖ = Real.exp (-L n i) := by
    filter_upwards [hx] with i hi n hn
    simp only [term,L,norm_mul,norm_prod,norm_pow,
      F.norm_constant (mem_support_iff.mp hn), one_mul, hi, ← Real.exp_nat_mul,
      mul_neg,← Real.exp_sum,Finset.sum_neg_distrib]
  have pw : ∀ᶠ i in U.f, ∀ n ∈ p.support, ∀ m ∈ p.support,
      n ≠ m → L n i ≠ L m i := by
    refine p.support.eventually_all.mpr fun n _ => p.support.eventually_all.mpr fun m _ => ?_
    rcases eq_or_ne n m with rfl|hne
    · exact Eventually.of_forall fun _ h => (h rfl).elim
    obtain ⟨j,hj⟩ : ∃ j, n j ≠ m j := by contrapose! hne; ext; exact hne _
    filter_upwards [band_ne_zero hs hd (L := fun j => n j - (m j:ℝ))
      ⟨j,sub_ne_zero.mpr (by exact_mod_cast hj)⟩] with i hi _
    simpa only [sub_mul,Finset.sum_sub_distrib,Ne,sub_eq_zero] using hi
  have hne := support_nonempty.mpr hp
  obtain ⟨n,hn⟩ := hne
  have tendL : Tendsto (L n) U.f (𝓝 0) := by
    simpa [L] using tendsto_finsetSum Finset.univ
      (fun j _ => (band_tendsto_zero hs hd j).const_mul (n j:ℝ))
  filter_upwards [size,pw,((Real.continuous_exp.tendsto _).comp tendL.neg).eventually (lt_mem_nhds (by simpa using hc))]
    with i hi hii hci
  rw [aeval_def,eval₂_eq',IsUltrametricDist.norm_sum_eq_sup'_of_pairwise_ne (support_nonempty.mpr hp)]
  · exact lt_of_lt_of_le (show c < ‖term i n‖ by rw [hi n hn]; exact hci)
      (Finset.le_sup' (fun m => ‖term i m‖) hn)
  · intro a ha b hb hab
    change ‖term i a‖ ≠ ‖term i b‖
    rw [hi a ha,hi b hb]
    exact Real.exp_injective.ne (neg_injective.ne (hii a ha b hb hab))

omit [Fintype ι] in
lemma aeval_cls {A : Type} [CommRing A] [Algebra G.k A]
    (x : I → ι → A) (p : MvPolynomial ι G.k) :
    aeval (fun j => U.cls (fun i => x i j)) p = U.cls (fun i => aeval (x i) p) := by
  let f : (I → A) →ₐ[G.k] U.H A := { __ := U.clsHom, commutes' := fun _ => rfl }
  refine (comp_aeval_apply (fun j i => x i j) f p).symm.trans (congrArg f (funext fun i => ?_))
  exact comp_aeval_apply (fun j i => x i j) (Pi.evalAlgHom G.k (fun _ => A) i) p

/-- Algebraic independence at coarse specialization. -/
lemma band_independent (hs : Tendsto s U.f (𝓝[>] 0))
    (hd : ∀ᶠ i in U.f, d i ∈ band N (s i))
    (x : ι → T.W) (xs : I → ι → F.K)
    (eq : ∀ j, T.generic (x j) = U.cls (fun i => xs i j))
    (hx : ∀ᶠ i in U.f, ∀ j, ‖xs i j‖ = Real.exp (-d i j)) :
    AlgebraicIndependent G.k (fun j => T.spec (x j)) := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  rw [← comp_aeval_apply, T.spec_zero, comp_aeval_apply, funext eq,
    aeval_cls, F.faint_cls] at hp
  by_contra h
  obtain ⟨c,hc,hc'⟩ := hp
  obtain ⟨_,hle,hlt⟩ := (hc'.and (band_aeval_big hs hd hx h hc)).exists
  exact hlt.not_ge hle

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
end

/-!
# Two-stage count of roots

For separating a cluster corresponding to selected components. A polynomial
specializes first into two factors; keep those roots which do not meet the second.
Bound their number if they specialize further to the same value. No separability
in either special fiber is needed.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Polynomial

noncomputable section

lemma selected_bound {R S k : Type*} [CommRing R] [CommRing S] [CommRing k]
    [IsDomain R] [IsDomain S] (f : R →+* S) (g : S →+* k) {p : R[X]}
    {F G : S[X]} (e : p.map f = F * G)
    (hne : F.map g ≠ 0) {n : ℕ} (r : Fin n → R)
    (hr : Function.Injective r) (hp : ∀ i, p.IsRoot (r i))
    (avoid : ∀ i, ¬ G.IsRoot (f (r i)))
    {a : k} (site : ∀ i, g (f (r i)) = a) :
    n ≤ rootMultiplicity a (F.map g) := by
  rw [le_rootMultiplicity_iff hne]
  clear hne
  induction n generalizing p F with
  | zero => simp
  | succ n ih =>
    obtain ⟨P,rfl⟩ := dvd_iff_isRoot.mpr (hp 0)
    rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C] at e
    have h := dvd_iff_isRoot.mp (show X - C (f (r 0)) ∣ F * G by rw [← e]; exact dvd_mul_right ..)
    rw [IsRoot.def,eval_mul,mul_eq_zero] at h
    obtain ⟨Q,rfl⟩ := dvd_iff_isRoot.mpr (show F.IsRoot _ from h.resolve_right (avoid 0))
    rw [Polynomial.map_mul, Polynomial.map_sub,map_X,map_C,site,pow_succ']
    rw [mul_assoc] at e
    refine mul_dvd_mul_left _ (ih ((mul_right_inj' (X_sub_C_ne_zero _)).mp e)
      (fun i => r i.succ) (hr.comp (Fin.succ_injective _)) ?_ (fun _ => avoid _) (fun _ => site _))
    intro i
    specialize hp i.succ
    rw [IsRoot.def,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero] at hp
    exact hp.resolve_left (sub_ne_zero.mpr (hr.ne (Fin.succ_ne_zero i)))

end
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
