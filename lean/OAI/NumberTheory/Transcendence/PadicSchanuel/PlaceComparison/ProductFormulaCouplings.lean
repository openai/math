module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.TensorSpanningStatement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.JointExistence
import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.GlobalProfiles
import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.PositiveExtension
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale

/-!
# Archimedean and p-adic couplings from a product-formula law

At an embedding over p, bound the local price by a function constant on
norm-equivalent embeddings. Tensor spanning then supplies the local
bridge inequality used to construct the p-adic coupling.

The argument adapts `Schanuel.Places.Existence`.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Places Coupling Filter Topology

variable {p : ℕ} [Fact p.Prime] {X I J : Type} {v : Profile} {x : X → ℂ}
  {f : ProductFormula.PadicAlgEquiv p → ℝ} {t : Tags} {L L' : Layout Plane X} {r b ε : ℝ}

lemma mapped_nz (σ : ProductFormula.PadicAlgEquiv p) (hx : x ≠ 0) : σ ∘ x ≠ 0 :=
  fun h => hx (funext fun i => σ.injective ((congrFun h i).trans (map_zero σ).symm))

lemma taggedₚ [Finite X] (x : X → ℂ) :
    ∃ t : Tags, ∀ σ τ : ProductFormula.PadicAlgEquiv p, CompatibleEmbeddings t σ τ →
      ∃ g : Arch, Fix g ∧ ∀ i, σ (g (x i)) = τ (x i) := by
  obtain ⟨t,tag⟩ := tagged x
  refine ⟨t, fun σ τ h => ?_⟩
  have nz : t.Pair (σ.trans σ.symm) (τ.trans σ.symm) := by
    have h' : σ.symm ((σ ∘ t.read) ⬝ᵥ (τ ∘ t.emit)) ≠ 0 :=
      (map_ne_zero _).mpr h
    simpa [Tags.Pair, dotProduct] using h'
  obtain ⟨g,hg,e⟩ := tag _ _ nz
  exact ⟨g,hg,fun i => σ.symm.injective (e i)⟩

section
variable [Fintype X] [Nonempty X]

def Major (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop :=
  ∀ {σ P}, AdmissiblePadicPrice P v σ → P.log L (σ ∘ x) ≤ f σ

lemma lower (hv : GlobalPadicProfile p v) (hx : x ≠ 0) (h : Major v L x f) (σ : ProductFormula.PadicAlgEquiv p) :
    (ProductFormula.padicPlace σ).lmax x ≤ f σ := by
  obtain ⟨P,hP⟩ := hv.prices σ
  refine le_trans ?_ (h hP)
  refine (ProductFormula.padicPlace σ).lmax_le hx (fun i => ?_)
  rw [P.exp_log L (mapped_nz σ hx)]
  exact (Real.rpow_one _).ge.trans (P.lower _ (σ ∘ x) i)

lemma major_of_warm [UltrametricAbsoluteValue ℂ] {u : LocalPriceExtension p} (hv : GlobalPadicProfile p v)
    (h : ∀ s : PadicSample u v 1, s.P.log L (s.π ∘ x) ≤ f s.σ) :
    Major v L x f := by
  intro σ P like
  have fr : LocalProfileBound (u.up P) v (u.emb σ) ⊤ := by
    constructor
    intro Y _ _ M y hy
    change (u.up P).ρ M (u.ι ∘ σ ∘ y) ≤ _ * vectorSupNorm (u.ι ∘ σ ∘ y) ^ (1:ℝ)
    rw [u.eq, u.eu_up]
    exact (hv.extend like).upper M hy
  exact le_trans (congrArg Real.log (u.eq P L (σ ∘ x))).ge (h ⟨σ,_,fr⟩)

/-- Symmetric means depending only on the norm, not an embedding at a
given place. -/
def EvenCost (f : ProductFormula.PadicAlgEquiv p → ℝ) : Prop :=
  ∀ σ τ : ProductFormula.PadicAlgEquiv p, (∀ z, ‖σ z‖ = ‖τ z‖) → f σ = f τ

lemma symmetrize (hv : GlobalPadicProfile p v) (hx : x ≠ 0) (h : Major v L x f) (hf : LogBoundedCylinder f) :
    ∃ g, Major v L x g ∧ LogBoundedCylinder g ∧ EvenCost g ∧ ∀ σ, g σ ≤ f σ := by
  let B (σ : ProductFormula.PadicAlgEquiv p) := f '' {τ | ∀ z, ‖τ z‖ = ‖σ z‖}
  have self (σ) : f σ ∈ B σ := ⟨σ,fun _ => rfl,rfl⟩
  let g σ := sInf (B σ)
  have bound {σ P} (like : AdmissiblePadicPrice P v σ) : ∀ b ∈ B σ, P.log L (σ ∘ x) ≤ b := by
    rintro _ ⟨τ,m,rfl⟩
    let e := τ.symm.trans σ
    have eq (z) : σ z = e (τ z) := by simp [e]
    have iso z : UltrametricAbsoluteValue.ν (e z) = UltrametricAbsoluteValue.ν z := by
      obtain ⟨z,rfl⟩ := τ.surjective z
      rw [← eq]
      exact (m z).symm
    have hl : AdmissiblePadicPrice (P.restrict e iso) v τ :=
      (localProfileBound_restrict_iff ..).mpr (like.congr (fun z _ => eq z))
    rw [show σ ∘ x = e ∘ τ ∘ x from funext fun _ => eq _]
    exact h hl
  have hm : Major v L x g :=
    fun {σ _} like => le_csInf ⟨_,self σ⟩ (bound like)
  have le (σ) : g σ ≤ f σ := by
    obtain ⟨P,like⟩ := hv.prices σ
    exact csInf_le ⟨_,fun _ hb => bound like _ hb⟩ (self σ)
  refine ⟨g, hm, ⟨(LogBoundedOn.lmax x).sandwich hf.light (lower hv hx hm) le, ?_⟩, ?_, le⟩
  · obtain ⟨s,hs,hv⟩ := hf.view
    have sub (σ σ' : ProductFormula.PadicAlgEquiv p) (e : ∀ z ∈ s, σ z = σ' z) : B σ ⊆ B σ' := by
      rintro _ ⟨τ,m,rfl⟩
      refine ⟨σ'.trans (σ.symm.trans τ), fun z => ?_, hv _ _ (fun z hz => ?_)⟩
      · simpa using m (σ.symm (σ' z))
      · simp [← e z hz]
    exact ⟨s,hs,fun _ _ e => congrArg sInf ((sub _ _ e).antisymm
      (sub _ _ fun z hz => (e z hz).symm))⟩
  · intro σ τ e
    simp only [g,B,e]

structure Match (v : Profile) (L : Layout Plane X) (x : X → ℂ) (f : ProductFormula.PadicAlgEquiv p → ℝ)
    (t : Tags) : Prop where
  icy {σ τ : ProductFormula.PadicAlgEquiv p} : CompatibleEmbeddings t σ τ → v.ρ L (σ.symm ∘ τ ∘ x) = v.ρ L x
  cap {σ τ P} : CompatibleEmbeddings t σ τ → AdmissiblePadicPrice P v σ → P.log L (τ ∘ x) ≤ f τ

lemma match_exists (hv : GlobalPadicProfile p v) (h : Major v L x f) (hf : LogBoundedCylinder f) :
    ∃ t, Match v L x f t := by
  obtain ⟨s,hs,view⟩ := hf.view
  have := hs.fintype
  obtain ⟨t,tag⟩ := taggedₚ (p := p) (Sum.elim x (Subtype.val : s → ℂ))
  refine ⟨t, ?_, ?_⟩
  · intro σ τ pair
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show g ∘ x = σ.symm ∘ τ ∘ x from funext fun i => σ.eq_symm_apply.mpr (e (.inl i))]
    exact hv.invariant L x hg
  · intro σ τ P pair like
    obtain ⟨g,hg,e⟩ := tag _ _ pair
    rw [← show (g.trans σ) ∘ x = τ ∘ x from funext fun i => e (.inl i),
      ← view (g.trans σ) τ (fun z hz => e (.inr ⟨z,hz⟩))]
    exact h (σ := g.trans σ) (like.congr (fun z hz => congrArg σ (hg z hz).symm))

end

section
variable [Finite X] [Nonempty X]

lemma ice_smul (v : Profile) (L : Layout Plane X) (x : X → ℂ) {c : ℂ} (hc : c ≠ 0) :
    ice v L (c • x) = ice v L x := by
  refine congrArg Real.log (le_antisymm (v.smul_le ..) ?_)
  simpa [hc] using v.smul_le L (c • x) c⁻¹

lemma extract (v : Profile) {s : Finset Plane} (hs : L.supp ⊆ s)
    (hx : x ≠ 0)
    [Fintype J] [Nonempty J] {d : ℝ} (hd : Fintype.card J ≤ Real.exp d)
    {c : J → ℂ} {y : J → X → ℂ} (eq : x = ∑ j, c j • y j) :
    ∃ j, c j ≠ 0 ∧ y j ≠ 0 ∧ ice v L x ≤ ice v L (y j) + v.overhead s * d := by
  obtain ⟨j,h⟩ := v.sum hs (fun j => c j • y j)
  rw [← eq, mul_comm (v.overhead s), Real.rpow_mul (by norm_num), rpow_bits] at h
  have hp := ice_pos_exp v L hx
  have nz : c j • y j ≠ 0 := by
    intro e
    rw [e,v.zero,zero_mul] at h
    exact hp.not_ge h
  obtain ⟨hc,hy⟩ := smul_ne_zero_iff.mp nz
  refine ⟨j,hc,hy,(Real.log_le_log hp h).trans ?_⟩
  rw [← ice_smul v L _ hc, Real.log_mul (ice_pos_exp v L nz).ne' (by positivity),
    Real.log_rpow (by positivity)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.log_le_iff_le_exp (by positivity)).mpr hd) (v.overhead_nn s))

lemma ice_tpi [Fintype I] (v : Profile) (L : Layout Plane X)
    {z : I → X → ℂ} (hz : ∀ i, z i ≠ 0) :
    ice v (Layout.pi fun _ : I => L) (tpi z) = ∑ i, ice v L (z i) := by
  unfold ice
  rw [v.prod, Real.log_prod (fun i _ => (ice_pos_exp v L (hz i)).ne')]

end

section
variable [Fintype X] [Nonempty X]

lemma seed_S (hv : GlobalPadicProfile p v) (h : Move 1 L L' r) (hx : x ≠ 0)
    (int : ∃ n : ℕ, ∀ w, IsIntegral ℤ ((p : ℂ) ^ n * x w)) :
    ∃ (σ : ProductFormula.PadicAlgEquiv p) (P : NonarchimedeanPrice ℂ_[p] 1) (τ : Arch), AdmissiblePadicPrice P v σ ∧
      due v L L' x r ≤ P.log L (σ ∘ x) + Real.log (eu (τ ∘ x)) := by
  obtain ⟨n,hn⟩ := int
  let c : ℂ := (p : ℂ) ^ n
  have hp := (Fact.out : p.Prime).pos
  have hc : c ≠ 0 := pow_ne_zero n (by exact_mod_cast hp.ne')
  obtain ⟨σ,P,τ,like,h⟩ := hv.weak h (smul_ne_zero hc hx) hn
  refine ⟨σ,P,τ,like,?_⟩
  unfold due at h ⊢
  rw [ice_smul _ _ _ hc, ice_smul _ _ _ hc,
    show σ ∘ (c • x) = σ c • (σ ∘ x) from funext fun _ => map_mul σ _ _,
    show τ ∘ (c • x) = τ c • (τ ∘ x) from funext fun _ => map_mul τ _ _,
    P.log_smul _ ((map_ne_zero _).mpr hc) (mapped_nz σ hx), one_mul, eu_smul,
    Real.log_mul (norm_ne_zero_iff.mpr ((map_ne_zero _).mpr hc))
      (eu_pos (conjugated_ne τ hx)).ne'] at h
  have debit : Real.log (UltrametricAbsoluteValue.ν (σ c)) = -Real.log ‖τ c‖ := by
    change (ProductFormula.padicPlace σ).log ((p : ℂ) ^ n) = _
    rw [Place.log_pow, ProductFormula.padicPlace_log_p]
    simp [c]
  linarith only [h, debit]

section
variable [Fintype I] [DecidableEq I] {y : (I → X) → ℂ} {s : Finset Plane}

omit [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X] in
lemma supp_repeat (hL : L.supp ⊆ s) :
    (Layout.pi fun _ : I => L).supp ⊆ s :=
  Set.Subset.trans (Layout.supp_pi _) (Set.iUnion_subset fun _ => hL)

lemma cold_cost (hL : L.supp ⊆ s)
    (hm : Match v L x f t) (hx : x ≠ 0)
    (hy : HasBoundedTensorExpansion t x f b ε y) (hne : y ≠ 0) (σ : ProductFormula.PadicAlgEquiv p) :
    ice v (Layout.pi fun _ : I => L) y ≤
      Fintype.card I * ice v L x + v.overhead s * (Fintype.card I * ε) := by
  obtain ⟨K,_,_,hk,τ,c,hc,eq⟩ := hy.rep σ
  have rep : y = ∑ k, σ.symm (c k) • tpi (fun i => σ.symm ∘ τ k i ∘ x) := by
    ext w
    simpa using congrArg σ.symm (congrFun eq w)
  obtain ⟨k,hk,-,h⟩ := extract v (supp_repeat hL) hne hk rep
  have pair := (hc k ((map_ne_zero _).mp hk)).1
  have nz i : σ.symm ∘ τ k i ∘ x ≠ 0 :=
    conjugated_ne ((τ k i).trans σ.symm) hx
  rw [ice_tpi v L nz] at h
  simpa [ice,hm.icy (pair _)] using h

lemma hot_cost (hs : s.Nonempty) (hL : L.supp ⊆ s)
    (hm : Match v L x f t) (hx : x ≠ 0)
    (hy : HasBoundedTensorExpansion t x f b ε y) (hne : y ≠ 0) {σ : ProductFormula.PadicAlgEquiv p} {P} (like : AdmissiblePadicPrice P v σ) :
    P.log (Layout.pi fun _ : I => L) (σ ∘ y) ≤
      width s * (Fintype.card I * ε) + Fintype.card I * b := by
  obtain ⟨K,_,_,hk,τ,c,hc,eq⟩ := hy.rep σ
  rw [eq]
  refine (P.log_sum_le hs (supp_repeat hL) (eq ▸ mapped_nz σ hne) ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left
      ((Real.log_le_iff_le_exp (by positivity)).mpr hk)
      (PeriodRelations.TensorCost.width_nonneg _)) le_rfl)
  intro k hk
  obtain ⟨nz,tz⟩ := smul_ne_zero_iff.mp hk
  rw [P.log_smul _ nz tz, one_mul, P.log_prod _ (fun i => mapped_nz (τ k i) hx)]
  obtain ⟨pair,bound⟩ := hc k nz
  refine le_trans (add_le_add ((Real.log_le_iff_le_exp (norm_pos_iff.mpr nz)).mpr bound)
    (Finset.sum_le_sum (fun i _ => hm.cap (pair i) like))) ?_
  simp

end

lemma afford (packing : TensorSpanning) (μ : ProductFormula.Law p) (hv : GlobalPadicProfile p v)
    (mv : Move 1 L L' r) (hx : x ≠ 0)
    (h : Major v L x f) (hf : LogBoundedCylinder f) (even : EvenCost f)
    (budget : μ.paid f + awayLogMean μ x < b) :
    due v L L' x r ≤ b := by
  classical
  obtain ⟨t,hm⟩ := match_exists hv h hf
  have fin := L.finite_supp.union L'.finite_supp
  let s := insert 0 fin.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  have hL : L.supp ⊆ s := fun _ hz =>
    Finset.mem_insert_of_mem (fin.mem_toFinset.mpr (Or.inl hz))
  have hL' : L'.supp ⊆ s := fun _ hz =>
    Finset.mem_insert_of_mem (fin.mem_toFinset.mpr (Or.inr hz))

  -- Compare as error ε→0
  let C := 3 * v.overhead s + width s + 1
  have lim : Tendsto (fun ε : ℝ => b + C * ε) (𝓝[>] 0) (𝓝 b) := by
    have cont : Continuous (fun ε : ℝ => b + C * ε) := by fun_prop
    simpa only [ContinuousWithinAt,mul_zero,add_zero] using
      cont.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine le_of_tendsto_of_tendsto tendsto_const_nhds lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  obtain ⟨I,_,_,_,J,_,_,card,y,c,hy,eq⟩ :=
    packing μ t x f b ε hx he hf.light even (lower hv hx h) budget

  -- Spanning gives a y with cold target price not too low
  have nz : tpi (fun _ : I => x) ≠ 0 := by
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hx
    exact Function.ne_iff.mpr ⟨fun _ => k, Finset.prod_ne_zero_iff.mpr (fun _ _ => hk)⟩
  obtain ⟨j,-,hne,tall⟩ := extract v (supp_repeat hL') nz card eq
  rw [ice_tpi v L' (fun _ => hx), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at tall

  -- But packed forces both hot and cold source prices down.
  -- Weak bridge brings target price down as well.
  obtain ⟨σ,P,τ,like,pays⟩ :=
    seed_S hv (Move.pi (fun _ : I => mv)) hne (hy j).integral
  have cold := cold_cost hL hm hx (hy j) hne σ
  have hot := hot_cost hs hL hm hx (hy j) hne like
  have arch := (Real.log_le_iff_le_exp (eu_pos (conjugated_ne τ hne))).mpr ((hy j).arch τ)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at pays
  unfold C
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card I by positivity)
  unfold due at pays ⊢
  linarith only [pays, tall, hot, cold, arch]

end

lemma satisfiesBridgeBound [UltrametricAbsoluteValue ℂ] (packing : TensorSpanning) (hv : GlobalPadicProfile p v)
    (u : LocalPriceExtension p) (μ : ProductFormula.Law p) : SatisfiesBridgeBound μ u v := by
  intro X _ _ L L' r mv x hx f hf bound
  obtain ⟨g,h,hg,even,le⟩ := symmetrize hv hx (major_of_warm hv bound) hf
  exact le_of_forall_gt_imp_ge_of_dense fun b budget => afford packing μ hv mv hx h hg even
    ((add_le_add (μ.paid_mono hg.light hf.light le) le_rfl).trans_lt budget)

public theorem GlobalCouplingExistence.of_tensor_spanning [Arith.TransferLaws]
    (seed : JointArchimedeanPadicPrices) (packing : TensorSpanning) (extend : NonarchimedeanPriceExtension) : GlobalCouplingExistence := by
  intro p _
  obtain ⟨inst,⟨u⟩⟩ := extend p
  obtain ⟨v,hv,first⟩ := exists_globalPadicProfile seed p
  exact ⟨inst,u,v,hv.tight,hv.conic,adjustable_of_bridge_bound hv.toTightConic first (satisfiesBridgeBound packing hv u)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison
