module

public import Mathlib.Analysis.Normed.Module.Connected

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.HodgePatches
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import Mathlib.Topology.Baire.Lemmas

/-!
# Diffuse color — analyticity and countability
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization

open Groups Matrix
open scoped ComplexOrder

open AlgebraicGeometry Cell MumfordTate GaussManin RSys Module
open Filter Topology MatrixAnalytic
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {F : Family qbar d} {n : Type} [DecidableEq n] [Fintype n]
variable {op : AddMonoid.End F.DR} {e : F.Frame n} {a w : ℤ} {ρ : F.R →+* ℂ} {A : Sky n}

variable {σ : qbar →+* ℂ} {U V D : Set ℂ}

abbrev Big (U : Set ℂ) := ¬ IsMeagre U

lemma Big.nonempty (hu : Big U) : U.Nonempty := by
  by_contra! no
  exact hu (by rw [no, IsMeagre, Set.compl_empty]; exact univ_mem)

lemma Big.mono (hu : Big U) (le : U ⊆ V) : Big V :=
  fun h ↦ hu (h.mono le)

lemma Big.select {ι : Type*} [Countable ι] (hu : Big U) (P : ι → ℂ → Prop)
    (h : ∀ z ∈ U, ∃ i, P i z) :
    ∃ i, Big {z | P i z} := by
  by_contra! no
  exact hu ((isMeagre_iUnion no).mono
    (fun z hz ↦ Set.mem_iUnion.mpr (h z hz)))

lemma diffuse (hd : IsPreconnected D) (big : Big (V ∩ D))
    (patch : ∀ z ∈ D, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ⊆ D ∧
      (Big (V ∩ U) → U ⊆ V)) :
    D ⊆ V := by
  choose P o mem sub f using fun z : D => patch z z.property
  suffices D ⊆ interior V from this.trans interior_subset
  refine hd.subset_of_closure_inter_subset isOpen_interior ?_ ?_
  · obtain ⟨T,hT,e⟩ := TopologicalSpace.isOpen_iUnion_countable P o
    have some : ∃ z, Big (V ∩ P z) := by
      by_contra! no
      apply big
      have cover : IsMeagre (⋃ z ∈ T, V ∩ P z) :=
        isMeagre_biUnion hT fun z _ ↦ no z
      simp only [← Set.inter_iUnion, e] at cover
      apply cover.mono
      exact fun z hz ↦ ⟨hz.1,Set.mem_iUnion.mpr ⟨⟨z,hz.2⟩,mem _⟩⟩
    obtain ⟨z,hz⟩ := some
    exact ⟨z,z.property,interior_maximal (f z hz) (o z) (mem z)⟩
  · rintro x ⟨cl,hx⟩
    let z : D := ⟨x,hx⟩
    have ne : (P z ∩ interior V).Nonempty :=
      mem_closure_iff.mp cl _ (o z) (mem z)
    have hb : Big (P z ∩ interior V) :=
      not_isMeagre_of_isOpen ((o z).inter isOpen_interior) ne
    exact interior_maximal (f z (hb.mono (fun _ h ↦ ⟨interior_subset h.2,h.1⟩))) (o z) (mem z)

lemma big_transc : Big {z : ℂ | Transcendental ℚ z} := by
  apply not_isMeagre_of_mem_residual
  change IsMeagre {z : ℂ | IsAlgebraic ℚ z}
  rw [← Set.biUnion_of_singleton (s := {z : ℂ | IsAlgebraic ℚ z})]
  exact isMeagre_biUnion (Algebraic.countable ℚ ℂ) fun z _ ↦
    IsNowhereDense.isMeagre (by rw [IsNowhereDense, closure_singleton, interior_singleton])

lemma Big.identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℂ → E}
    (big : Big V) (sub : V ⊆ U) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℝ f U) (hg : AnalyticOnNhd ℝ g U)
    (eq : Set.EqOn f g V) : Set.EqOn f g U := by
  obtain ⟨x,hx⟩ : (interior (closure V)).Nonempty := by
    by_contra! no
    exact big (IsNowhereDense.isMeagre no)
  obtain ⟨z,hz,hv⟩ := mem_closure_iff.mp (interior_subset hx) _ isOpen_interior hx
  have on : Set.EqOn f g (U ∩ closure V) :=
    eq.of_subset_closure (hf.continuousOn.mono Set.inter_subset_left)
      (hg.continuousOn.mono Set.inter_subset_left)
      (Set.subset_inter sub subset_closure) Set.inter_subset_right
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hc (sub hv) <| mem_of_superset
    (inter_mem (ho.mem_nhds (sub hv)) (mem_interior_iff_mem_nhds.mp hz))
    (fun _ h ↦ on h)

lemma connected_domain (F : Family qbar d) (σ : qbar →+* ℂ) :
    IsPreconnected (Domain F.D σ) := by
  rw [← compl_compl (Domain F.D σ)]
  refine (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) ?_).2
  refine (Algebraic.countable ℚ ℂ).mono (fun z h ↦ ?_)
  by_contra hz
  exact h (transc F σ hz).choose_spec.2.mem

lemma Dawn.universal {ι : Type} [Countable ι] (h : Dawn op e a)
    (P : ι → (F.R →+* ℂ) → Sky n → Prop)
    (gen : ∀ z : ℂ, Transcendental ℚ z →
      ∃ i, ∀ ρ A, Fiber e a ρ A → ρ F.u = z → P i ρ A)
    (change : ∀ i ρ A B, Fiber e a ρ A → Fiber e a ρ B → P i ρ A → P i ρ B)
    (patch : ∀ i σ U (s : Sun e a σ U),
      Big {z | z ∈ U ∧ P i (s.ev z) (s.X z)} → ∀ z ∈ U, P i (s.ev z) (s.X z)) :
    ∃ i, ∀ ρ A, Fiber e a ρ A → P i ρ A := by
  obtain ⟨i,big⟩ := big_transc.select
    (fun i z ↦ Transcendental ℚ z ∧ ∀ ρ A, Fiber e a ρ A → ρ F.u = z → P i ρ A)
    (fun z hz ↦ (gen z hz).imp fun i hi ↦ ⟨hz,hi⟩)
  refine ⟨i,fun ρ A hA ↦ ?_⟩
  let σ := ρ.comp (algebraMap qbar _)
  let V : Set ℂ := {z | ∀ τ B, Fiber e a τ B → Eval F.D σ z τ → P i τ B}
  have ev : Eval F.D σ (ρ F.u) ρ := ⟨rfl,rfl⟩
  suffices sub : Domain F.D σ ⊆ V from sub ev.mem ρ A hA ev
  refine diffuse (connected_domain F σ) (big.mono ?_) ?_
  · exact fun z hz ↦ ⟨fun τ B hb et ↦ hz.2 τ B hb et.2,(transc F σ hz.1).choose_spec.2.mem⟩
  · intro z hz
    obtain ⟨U,u,s,_⟩ := h.patch σ z hz
    refine ⟨U,s.opn,u,fun _ hu ↦ (s.spec _ hu).mem,?_⟩
    intro hb t ht τ B hB et
    obtain rfl := et.unique (s.spec t ht)
    exact change _ _ _ _ (s.fiber t ht) hB (patch i σ U s
      (hb.mono (fun x hx ↦ ⟨hx.2, hx.1 _ _ (s.fiber x hx.2) (s.spec x hx.2)⟩)) t ht)

namespace Sun
variable (s : Sun e a σ U) {z : ℂ}

lemma period (hz : z ∈ U) : AnalyticAt ℂ (fun t ↦ (s.X t).P.val) z :=
  analyticAt_matrix_iff.mpr (fun i j ↦ s.analytic i j z hz)

lemma mat {m k : Type} [Fintype m] [Fintype k] (hz : z ∈ U) (B : Matrix m k F.R) :
    AnalyticAt ℂ (fun t ↦ B.map (s.ev t)) z :=
  analyticAt_matrix_iff.mpr (fun i j ↦ s.analytic_ev (B i j) z hz)

lemma static {m : Type} [Fintype m] [DecidableEq m]
    (S : Stripe F.R m) (L : Sub m) (p : ℂ → GL m ℂ)
    (an : AnalyticOnNhd ℝ (fun z ↦ (p z).val) U)
    (big : Big V) (sub : V ⊆ U) (eq : ∀ z ∈ V, S.val (s.ev z) = glSub (p z) L) :
    ∀ z ∈ U, S.val (s.ev z) = glSub (p z) L := by
  intro z hz
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,hx,rfl⟩
    have a (t) (ht : t ∈ U) : AnalyticAt ℝ (fun y ↦ (p y).val *ᵥ x) t :=
      (an t ht).matrix_mulVec analyticAt_const
    apply (S.mem_val _).mpr
    refine big.identity sub s.opn s.conn.2
      (fun t ht ↦ (s.mat ht S.proj).restrictScalars.matrix_mulVec (a t ht)) a ?_ hz
    exact fun t ht ↦ (S.mem_val _).mp ((eq t ht).ge ⟨_,hx,rfl⟩)
  · obtain ⟨t,ht⟩ := big.nonempty
    rw [finrank_glSub, S.dim, ← S.dim (s.ev t), eq t ht, finrank_glSub]

end Sun

variable [ArchTateTheory] [HodgePolar] [Marked.GenericSources] [Spread.BasicFacts.{0}]

lemma Dawn.W (h : Dawn op e a) (w : ℤ) :
    ∃ S : Stripe F.R n, ∀ ρ A, Fiber e a ρ A → S.val ρ = weight A w := by
  have := count_R F
  refine h.universal _ ?_ ?_ ?_
  · intro z hz
    obtain ⟨S,_,v⟩ := generic h.framed e a w hz
    exact ⟨S,fun _ _ ha ez ↦ (v _ _ ha ez).1⟩
  · exact fun _ _ _ _ ha hb eq ↦ eq.trans (ha.weight_eq hb w)
  · intro S σ U s big z hz
    rw [weight, s.weight z hz]
    refine s.static S _ _ (fun _ ht ↦ (s.period ht).restrictScalars) big
      (fun _ ht ↦ ht.1) ?_ z hz
    intro t ht
    rw [← s.weight t ht.1]
    exact ht.2

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization
