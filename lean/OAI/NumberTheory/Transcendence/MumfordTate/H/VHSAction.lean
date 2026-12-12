module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy


/-!
# Action of the marking group

The group preserving polarization and marking acts on the flag domain with discrete
orbits and finite stabilizers. Two horizontal families agreeing up to this action
on a connected open set agree up to a fixed element.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

section

omit [FiniteDimensional ℂ V]

/-- Group of marking changes. -/
def Model.group (M : Model V) : Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {g | (∀ u v, M.h (g u) (g v) = M.h u v) ∧ (∀ v, g v ∈ M.Λ ↔ v ∈ M.Λ)}
  one_mem' := ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' hx hy := ⟨fun u v => (hx.1 _ _).trans (hy.1 u v), fun v => (hx.2 _).trans (hy.2 v)⟩
  inv_mem' := by
    intro g hg
    constructor
    · intro u v; rw [← hg.1]; simp
    · intro u; rw [← hg.2]; simp

namespace Flag

instance : SMul M.group (Flag M) where
  smul g F :=
    { fil := fun i => (F.fil i).map g.val.toLinearMap
      pos := by
        constructor
        · exact fun _ _ h => Submodule.map_mono (F.pos.anti h)
        · simp [F.pos.top]
        · simp [F.pos.bot]
        · rintro i _ ⟨v,hv,rfl⟩ hn h
          change 0 < _ * (M.h (g.val v) (g.val v)).re
          rw [g.property.1]
          refine F.pos.pos i v hv (by rintro rfl; exact hn (map_zero _)) fun w hw => ?_
          rw [← g.property.1]
          exact h _ ⟨w,hw,rfl⟩ }

variable (g : M.group) (F : Flag M)

lemma mem_smul (v : V) (i : ℤ) :
    g.val v ∈ (g • F).fil i ↔ v ∈ F.fil i := by
  change _ ∈ (F.fil i).map g.val.toLinearMap ↔ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

lemma smul_iff (G : Fil V) :
    (g • F).fil = G ↔ ∀ i v, g.val v ∈ G i ↔ v ∈ F.fil i := by
  constructor
  · rintro rfl; exact fun i v => mem_smul ..
  · intro h
    ext i v
    obtain ⟨w, rfl⟩ := g.val.surjective v
    rw [mem_smul, h]

lemma finrank_smul (i : ℤ) :
    Module.finrank ℂ ((g • F).fil i) = Module.finrank ℂ (F.fil i) :=
  (g.val.submoduleMap (F.fil i)).finrank_eq.symm

instance : MulAction M.group (Flag M) where
  one_smul F := Flag.ext ((smul_iff 1 F _).mpr fun _ _ => Iff.rfl)
  mul_smul g h F := Flag.ext ((smul_iff (g*h) F _).mpr fun i v =>
    (mem_smul g (h • F) (h.val v) i).trans (mem_smul h F v i))

def obs : Set (Fil V) := M.orbit F.fil

lemma mem_obs_iff (G : Fil V) : G ∈ F.obs ↔ ∃ g : M.group, (g • F).fil = G := by
  constructor
  · rintro ⟨g,hp,hs,h⟩
    exact ⟨⟨g,hp,hs⟩, (smul_iff ..).mpr h⟩
  · rintro ⟨g,h⟩
    exact ⟨g.val,g.property.1,g.property.2,(smul_iff ..).mp h⟩

lemma mem_obs : F.fil ∈ F.obs := (F.mem_obs_iff _).mpr ⟨1, by rw [one_smul]⟩

@[simp] lemma obs_smul : (g • F).obs = F.obs := by
  ext G
  rw [mem_obs_iff, mem_obs_iff]
  constructor
  · rintro ⟨h,rfl⟩; exact ⟨h*g, by rw [mul_smul]⟩
  · rintro ⟨h,rfl⟩; exact ⟨h*g⁻¹, by rw [mul_smul, inv_smul_smul]⟩

variable {F} {G : Flag M}

lemma of_mem_obs (h : G.fil ∈ F.obs) : ∃ g : M.group, g • F = G :=
  let ⟨g,hg⟩ := (F.mem_obs_iff _).mp h; ⟨g,Flag.ext hg⟩

lemma of_obs_eq (h : F.obs = G.obs) : ∃ g : M.group, g • F = G :=
  of_mem_obs (by rw [h]; exact G.mem_obs)

lemma positive_of_mem_obs {A : Fil V} (h : A ∈ F.obs) : M.Positive A := by
  obtain ⟨g,rfl⟩ := (F.mem_obs_iff _).mp h
  exact (g • F).pos

end Flag

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Invisible space for Flag-valued maps. -/
abbrev ker (F : E → Flag M) (x : E) : Submodule ℂ E :=
  invisible (fun y => (F y).fil) x

section

variable (g : M.group) {F : E → Flag M} {x : E} {i : ℤ} {s : E → V}

lemma IsSection.smul (h : IsSection (fun y => (F y).fil) x i s) :
    IsSection (fun y => (g • F y).fil) x i (g.val ∘ s) where
  hol := (g.val.toContinuousLinearEquiv.analyticAt _).comp h.hol
  mem := h.mem.mono fun _ hy => (Flag.mem_smul ..).mpr hy

lemma IsSection.deriv_smul (h : IsSection (fun y => (F y).fil) x i s) (a : E) :
    fderiv ℂ (g.val ∘ s) x a = g.val (fderiv ℂ s x a) :=
  DFunLike.congr_fun
    (g.val.toContinuousLinearEquiv.hasFDerivAt.comp x h.hol.differentiableAt.hasFDerivAt).fderiv a

lemma Horizontal.smul (h : HAt F x) : HAt (fun y => g • F y) x where
  rank i := (h.rank i).mono fun _ hy => by simpa only [Flag.finrank_smul]
  lift i v hv := by
    obtain ⟨w,rfl⟩ := g.val.surjective v
    obtain ⟨s,hs,hsx,hds⟩ := h.lift i w ((Flag.mem_smul ..).mp hv)
    refine ⟨_, hs.smul g, congrArg _ hsx, fun a => ?_⟩
    rw [hs.deriv_smul]
    exact (Flag.mem_smul ..).mpr (hds _)

variable (F x)

lemma ker_smul_le : ker (fun y => g • F y) x ≤ ker F x := by
  intro a ha j t ht
  have hd := ha _ _ (ht.smul g)
  rw [ht.deriv_smul] at hd
  exact (Flag.mem_smul ..).mp hd

lemma ker_smul : ker (fun y => g • F y) x = ker F x :=
  (ker_smul_le g F x).antisymm
    (by simpa using ker_smul_le g⁻¹ (fun y => g • F y) x)

end

namespace Flag

variable {K L : Set (Flag M)}

lemma P_smul (F : Flag M) (g : M.group) (v : V) (i : ℤ) :
    (g • F).P i (g.val v) = g.val (F.P i v) := by
  refine (g • F).eq_of_h ((g • F).P_mem _ _) ((mem_smul ..).mpr (F.P_mem ..)) ?_
  intro w hw
  rw [(g • F).h_P _ hw]
  obtain ⟨x,rfl⟩ := g.val.surjective w
  rw [g.property.1, g.property.1, F.h_P _ ((mem_smul ..).mp hw)]

lemma energy_const (F : Flag M) (g : M.group) (v : V) :
    (g • F).energy (g.val v) = F.energy v := by
  simp only [energy, mass_stair, stair, P_smul, g.property.1]

lemma coercive (hk : IsCompact K) :
    ∃ c > (0 : ℝ), ∀ F ∈ K, ∀ v : V, c * ‖v‖^2 ≤ F.energy v := by
  obtain ⟨c,hc,he⟩ := (hk.prod (isCompact_sphere (0 : V) 1)).exists_forall_le'
    (continuous_energy continuous_fst continuous_snd).continuousOn (fun z hz =>
      z.1.energy_pos (by
        have h := hz.2
        intro h0
        simp [h0] at h))
  refine ⟨c,hc,fun F hF v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  have vn := norm_pos_iff.mpr hv
  have h : c ≤ F.energy (‖v‖⁻¹ • v) := he (F,_) ⟨hF,by simp [norm_smul,vn.ne']⟩
  rw [energy_smul] at h
  field_simp at h
  exact h

lemma finite_transport (hk : IsCompact K) (hl : IsCompact L) :
    {g : M.group | ∃ F ∈ K, g • F ∈ L}.Finite := by
  obtain ⟨c,hc,h⟩ := coercive hl
  have fg : (Submodule.span ℂ M.Λ).FG := M.spans ▸ Module.Finite.fg_top
  obtain ⟨S,hS,hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  choose R hR using fun v : S =>
    hk.bddAbove_image (continuous_energy continuous_id (continuous_const (y := v.val))).continuousOn
  let A (v : S) := Metric.closedBall (0 : V) √(R v / c) ∩ M.Λ
  have finite (v : S) : (A v).Finite :=
    ((isCompact_closedBall ..).inter_right M.closed).finite
      (M.discrete.mono Set.inter_subset_right)
  refine (Set.Finite.pi' finite).of_injOn (f := fun g v => g.val v.val) ?_ ?_
  · rintro g ⟨F,hF,hg⟩ v
    refine ⟨?_, (g.property.2 _).mpr (hS v.property)⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀' hc]
    exact (h _ hg _).trans (by rw [energy_const]; exact hR v (Set.mem_image_of_mem _ hF))
  · intro g _ g' _ e
    exact Subtype.ext (LinearEquiv.toLinearMap_injective
      (LinearMap.ext_on (hs.symm.trans M.spans) (fun v hv => congrFun e ⟨v,hv⟩)))

instance : ProperlyDiscontinuousSMul M.group (Flag M) where
  finite_disjoint_inter_image hk hl := (finite_transport hk hl).subset (by
    rintro g ⟨_,⟨F,hf,rfl⟩,hg⟩; exact ⟨F,hf,hg⟩)

instance : ContinuousConstSMul M.group (Flag M) where
  continuous_const_smul g := by
    apply embedding_P.isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro i
    let A : Op V := g.val.toContinuousLinearEquiv.toContinuousLinearMap
    let B : Op V := g.val.symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he (F : Flag M) : (g • F).P i = A * F.P i * B := by
      ext v
      obtain ⟨w,rfl⟩ := g.val.surjective v
      change _ = g.val (F.P i (g.val.symm (g.val w)))
      rw [P_smul, g.val.symm_apply_apply]
    simp only [Function.comp_apply, he]
    exact (continuous_const.mul (continuous_P i)).mul continuous_const

lemma eventually_isolated (F : Flag M) :
    ∀ᶠ G in 𝓝 F, G.obs = F.obs → G = F := by
  obtain ⟨U,hU,h⟩ := ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self M.group F
  filter_upwards [hU] with G hg e
  obtain ⟨g,rfl⟩ := of_obs_eq e.symm
  exact h g ⟨_, ⟨F, mem_of_mem_nhds hU, rfl⟩, hg⟩

lemma finite_exponent (F : Flag M) :
    ∃ n : ℕ, 0 < n ∧ ∀ g : M.group, g • F = F → g^n = 1 := by
  let S := MulAction.stabilizer M.group F
  have : Finite S := (ProperlyDiscontinuousSMul.finite_stabilizer F).to_subtype
  exact ⟨Nat.card S, Nat.card_pos, fun g h =>
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨g,h⟩ : S)))⟩

end Flag

lemma Model.finite_iso (M : Model V) (F G : Fil V) (pos : M.Positive F) :
    {g : V ≃ₗ[ℂ] V | (∀ u v, M.h (g u) (g v) = M.h u v) ∧
      (∀ v, g v ∈ M.Λ ↔ v ∈ M.Λ) ∧
      ∀ p v, g v ∈ G p ↔ v ∈ F p}.Finite := by
  let A : Flag M := ⟨F,pos⟩
  have hc : IsCompact {B : Flag M | B.fil = G} :=
    Set.Subsingleton.isCompact (fun _ h _ h' => Flag.ext (h.trans h'.symm))
  apply ((Flag.finite_transport (K := {A}) isCompact_singleton hc).image Subtype.val).subset
  rintro g ⟨h,k,e⟩
  exact ⟨⟨g,h,k⟩, ⟨A, rfl, (Flag.smul_iff ..).mpr e⟩, rfl⟩

/-! ## Rigidity -/

variable {F G : E → Flag M} {x : E} {U : Set E}

lemma identity_principle
    (hf : ∀ z ∈ U, HAt F z) (hg : ∀ z ∈ U, HAt G z) (hc : IsPreconnected U)
    (hx : x ∈ U) (he : F =ᶠ[𝓝 x] G) : Set.EqOn F G U := by
  intro y hy
  apply Flag.P_injective
  funext i
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun z hz => (hf z hz).analyticAt_P i) (fun z hz => (hg z hz).analyticAt_P i)
    hc hx (he.fun_comp (Flag.P · i)) hy

lemma related
    (hf : ∀ z ∈ U, HAt F z) (hg : ∀ z ∈ U, HAt G z) (hc : IsPreconnected U)
    (he : ∀ z ∈ U, (F z).obs = (G z).obs)
    (hint : (interior U).Nonempty) :
    ∃ g : M.group, Set.EqOn (fun z => g • F z) G U := by
  have shrink (s : Set M.group) (hs : s.Finite) (y : E) (hu : U ∈ 𝓝 y)
      (hy : ∀ᶠ z in 𝓝 y, ∃ g ∈ s, g • F z = G z) :
      ∃ g : M.group, Set.EqOn (fun z => g • F z) G U := by
    induction s, hs using Set.Finite.induction_on generalizing y with
    | empty => simpa using hy.self_of_nhds
    | @insert a s _ _ ih =>
      have ha : ∀ z ∈ U, HAt (fun w => a • F w) z :=
        fun z hz => (hf z hz).smul a
      by_cases h : ∀ᶠ z in 𝓝 y, a • F z = G z
      · exact ⟨a, identity_principle ha hg hc (mem_of_mem_nhds hu) h⟩
      obtain ⟨z,hz,hzu,hzy⟩ := ((not_eventually.mp h).and_eventually
        ((eventually_eventually_nhds.mpr hu).and (eventually_eventually_nhds.mpr hy))).exists
      have zu := mem_of_mem_nhds hzu
      apply ih z hzu
      filter_upwards [hzy, ((ha z zu).continuousAt.ne_iff_eventually_ne
        (hg z zu).continuousAt).mp hz] with w hw hno
      obtain ⟨g,(rfl | gs),eg⟩ := hw
      · exact (hno eg).elim
      · exact ⟨g,gs,eg⟩
  obtain ⟨x,hx⟩ := hint
  obtain ⟨K,kc,kn⟩ := exists_compact_mem_nhds (F x)
  obtain ⟨L,lc,ln⟩ := exists_compact_mem_nhds (G x)
  have xu := interior_subset hx
  rw [mem_interior_iff_mem_nhds] at hx
  apply shrink _ (Flag.finite_transport kc lc) x hx
  filter_upwards [hx, (hf x xu).continuousAt.eventually kn, (hg x xu).continuousAt.eventually ln]
    with z zu zk zl
  obtain ⟨g,e⟩ := Flag.of_obs_eq (he z zu)
  exact ⟨g, ⟨F z,zk,e.symm ▸ zl⟩, e⟩

/-! ## Continuation on a convex domain -/

/-- Pointwise branch condition. -/
def Branch (obs : E → Set (Fil V)) (F : E → Flag M) (x : E) : Prop :=
  HAt F x ∧ obs x = (F x).obs

namespace Branch

open Metric

variable {obs : E → Set (Fil V)}

omit [FiniteDimensional ℂ V] in
lemma congr (hf : Branch obs F x) (e : F =ᶠ[𝓝 x] G) : Branch obs G x :=
  ⟨hf.1.congr (e.fun_comp Flag.fil), hf.2.trans (congrArg Flag.obs e.eq_of_nhds)⟩

lemma smul (hf : Branch obs F x) (g : M.group) :
    Branch obs (fun y => g • F y) x :=
  ⟨hf.1.smul _, hf.2.trans (Flag.obs_smul g (F x)).symm⟩

lemma ker_eq (hf : ∀ᶠ y in 𝓝 x, Branch obs F y)
    (hg : ∀ᶠ y in 𝓝 x, Branch obs G y) : ker F x = ker G x := by
  obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp (hf.and hg)
  obtain ⟨g,e⟩ := related
    (fun y hy => (h y hy).1.1) (fun y hy => (h y hy).2.1)
    (convex_ball _ _).isPreconnected
    (fun y hy => (h y hy).1.2.symm.trans (h y hy).2.2) (by rw [isOpen_ball.interior_eq]; exact ⟨_, mem_ball_self hr⟩)
  rw [← ker_smul g]
  exact invisible_congr ((e.eventuallyEq_of_mem (ball_mem_nhds _ hr)).fun_comp Flag.fil)

private lemma glue {T : Set E}
    (ou : IsOpen U) (cu : Convex ℝ U) (ot : IsOpen T) (ct : Convex ℝ T)
    (hf : ∀ y ∈ U, Branch obs F y) (hg : ∀ y ∈ T, Branch obs G y)
    (ne : (T ∩ U).Nonempty) :
    ∃ H, Set.EqOn H F U ∧ ∀ y ∈ U ∪ T, Branch obs H y := by
  classical
  obtain ⟨g,e⟩ := related (U := T ∩ U)
    (fun y hy => (hg y hy.1).1) (fun y hy => (hf y hy.2).1)
    (ct.inter cu).isPreconnected
    (fun y hy => (hg y hy.1).2.symm.trans (hf y hy.2).2)
    (by rwa [(ot.inter ou).interior_eq])
  let H (y : E) := if y ∈ U then F y else g • G y
  have eu : Set.EqOn H F U := fun _ h => ite_eq_left h
  have et : Set.EqOn (fun y => g • G y) H T := by
    intro y hy; unfold H; split
    next h => exact e ⟨hy,h⟩
    · rfl
  refine ⟨H,eu,?_⟩
  rintro y (hy|hy)
  · exact (hf y hy).congr (eu.symm.eventuallyEq_of_mem (ou.mem_nhds hy))
  · exact ((hg y hy).smul g).congr (et.eventuallyEq_of_mem (ot.mem_nhds hy))

private lemma to_point (cu : Convex ℝ U)
    (loc : ∀ y ∈ U, ∃ G : E → Flag M, ∀ᶠ z in 𝓝 y, Branch obs G z)
    (hx : x ∈ U) (hf : ∀ᶠ z in 𝓝 x, Branch obs F z)
    (y : E) (hy : y ∈ U) :
    ∃ (T : Set E) (H : E → Flag M), IsOpen T ∧ Convex ℝ T ∧ x ∈ T ∧ y ∈ T ∧
      H =ᶠ[𝓝 x] F ∧ ∀ z ∈ T, Branch obs H z := by
  let p : ℝ →ᵃ[ℝ] E := AffineMap.lineMap x y
  have cp : Continuous p := AffineMap.lineMap_continuous
  have px : p 0 = x := AffineMap.lineMap_apply_zero ..
  have py : p 1 = y := AffineMap.lineMap_apply_one ..
  have patch (s : unitInterval) :
      ∃ (r : ℝ) (G : E → Flag M), 0 < r ∧ ∀ z ∈ ball (p s) r, Branch obs G z := by
    obtain ⟨G,hg⟩ := loc (p s) (cu.mapsTo_lineMap hx hy s.property)
    obtain ⟨r,hr,h⟩ := eventually_nhds_iff_ball.mp hg
    exact ⟨r,G,hr,h⟩
  choose r G hr hg using patch
  obtain ⟨t,t0,mono,⟨N,hN⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun s => (isOpen_ball (x := p s.val) (ε := r s)).preimage (cp.comp continuous_subtype_val))
    (fun s _ => Set.mem_iUnion.mpr ⟨s,mem_ball_self (hr s)⟩)
  let I (n : ℕ) := p '' Set.Icc 0 (t n).val
  have xi n : x ∈ I n := ⟨0, ⟨le_rfl,(t n).property.1⟩,px⟩
  suffices hb : ∀ n, ∃ (T : Set E) (H : E → Flag M), IsOpen T ∧ Convex ℝ T ∧ I n ⊆ T ∧
      H =ᶠ[𝓝 x] F ∧ ∀ z ∈ T, Branch obs H z by
    obtain ⟨T,H,a,b,c,d,h⟩ := hb N
    exact ⟨T,H,a,b,c (xi _), c ⟨1,by simp [hN],py⟩,d,h⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨d,hd,hs⟩ := eventually_nhds_iff_ball.mp hf
    exact ⟨_,F,isOpen_ball,convex_ball x d, by simp [I,t0,px,hd], .rfl, hs⟩
  | succ n ih =>
    obtain ⟨T,H,ot,ct,sub,e,h⟩ := ih
    obtain ⟨s,c⟩ := cover n
    have ne : (ball (p s) (r s) ∩ T).Nonempty :=
      ⟨p (t n), c (Set.left_mem_Icc.mpr (mono n.le_succ)),
        sub ⟨t n,⟨(t n).property.1,le_rfl⟩,rfl⟩⟩
    obtain ⟨J,j,hj⟩ := glue ot ct isOpen_ball (convex_ball ..) h (hg s) ne
    have sub' : I (n+1) ⊆ T ∪ ball (p s) (r s) := by
      rintro _ ⟨a,⟨al,ar⟩,rfl⟩
      rcases le_total a (t n).val with alt | alt
      · exact Or.inl (sub ⟨a,⟨al,alt⟩,rfl⟩)
      · exact Or.inr (@c ⟨a,al,ar.trans (t _).property.2⟩ ⟨alt,ar⟩)
    have ki : IsCompact (I (n+1)) := isCompact_Icc.image cp
    obtain ⟨d,hd,hs⟩ := ki.exists_thickening_subset_open (ot.union isOpen_ball) sub'
    exact ⟨thickening d (I (n+1)),J,isOpen_thickening,
      ((convex_Icc ..).affine_image p).thickening d,
      self_subset_thickening hd _,
      (j.eventuallyEq_of_mem (ot.mem_nhds (sub (xi n)))).trans e,
      fun z hz => hj z (hs hz)⟩

lemma continuation (ou : IsOpen U) (cu : Convex ℝ U)
    (loc : ∀ y ∈ U, ∃ G : E → Flag M, ∀ᶠ z in 𝓝 y, Branch obs G z)
    (hx : x ∈ U) {β : Fil V} (hβ : β ∈ obs x) :
    ∃ H : E → Flag M, (H x).fil = β ∧ ∀ y ∈ U, Branch obs H y := by
  classical
  obtain ⟨J,hJ⟩ := loc x hx
  choose T B ot ct xt mem e br using to_point cu loc hx hJ
  rw [hJ.self_of_nhds.2] at hβ
  obtain ⟨g,hg⟩ := ((J x).mem_obs_iff _).mp hβ
  let H (y : E) : Flag M := if hy : y ∈ U then B y hy y else J y
  have ex : H x = J x := (dite_eq_left hx).trans (e x hx).eq_of_nhds
  refine ⟨fun y => g • H y, by simpa only [ex], fun y hy => Branch.smul ?_ g⟩
  apply (br y hy y (mem y hy)).congr
  filter_upwards [ou.mem_nhds hy, (ot y hy).mem_nhds (mem y hy)] with z zu zt
  rw [show H z = B z zu z from dite_eq_left zu]
  exact identity_principle (U := T y hy ∩ T z zu)
    (fun w hw => (br y hy w hw.1).1) (fun w hw => (br z zu w hw.2).1)
    ((ct ..).inter (ct ..)).isPreconnected ⟨xt y hy,xt z zu⟩
    ((e y hy).trans (e z zu).symm) ⟨zt,mem z zu⟩

end Branch

/-! ## Internal API for Variation -/

namespace Model

omit [FiniteDimensional ℂ V] [NormedSpace ℂ E] in
lemma flagify {f : E → Fil V} (h : ∀ᶠ z in 𝓝 x, M.Positive (f z)) :
    ∃ F : E → Flag M, f =ᶠ[𝓝 x] (fun z => (F z).fil) := by
  classical
  refine ⟨fun z => if h' : M.Positive (f z) then ⟨f z,h'⟩ else ⟨f x,h.self_of_nhds⟩, ?_⟩
  filter_upwards [h] with z hz using by simp only [dite_eq_left hz]

def VarAt (M : Model V) (obs : E → Set (Fil V)) (x : E) (inj : Prop) : Prop :=
  (∀ᶠ z in 𝓝 x, obs z = ∅) ∨
  ∃ F, M.Lifts obs F x ∧ (inj → invisible F x = ⊥)

variable {obs : E → Set (Fil V)} {inj : Prop}

omit [FiniteDimensional ℂ V] in
lemma varAt_iff :
    M.VarAt obs x inj ↔
      (∀ᶠ z in 𝓝 x, obs z = ∅) ∨
      (∃ F : E → Flag M, (∀ᶠ z in 𝓝 x, Branch obs F z) ∧ (inj → ker F x = ⊥)) := by
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨f,hf,hi⟩
    obtain ⟨F,e⟩ := flagify (hf.mono fun _ h => h.1)
    refine ⟨F, ?_, fun h => (invisible_congr e.symm).trans (hi h)⟩
    filter_upwards [hf, eventually_eventually_nhds.mpr e] with z hz ez
    exact ⟨hz.2.1.congr ez, hz.2.2.trans (congrArg M.orbit ez.self_of_nhds)⟩
  · rintro ⟨F,hf,hi⟩
    exact ⟨_, hf.mono (fun z hz => ⟨(F z).pos,hz⟩),hi⟩

omit [FiniteDimensional ℂ V] in
lemma VarAt.comp [CompleteSpace E] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {z : D} {p : D → E} (h : M.VarAt obs (p z) inj)
    (hp : AnalyticAt ℂ p z) (hd : Function.Injective (fderiv ℂ p z)) :
    M.VarAt (obs ∘ p) z inj := by
  rcases h with h | ⟨f,hf,hi⟩
  · exact Or.inl (hp.continuousAt.eventually h)
  right
  refine ⟨f ∘ p, ?_, ?_⟩
  · have up : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ p w := hp.eventually_analyticAt
    filter_upwards [hp.continuousAt.eventually hf, up] with w hw aw
    exact ⟨hw.1,hw.2.1.comp aw,hw.2.2⟩
  · intro hin
    refine le_bot_iff.mp fun v hv => Submodule.mem_bot _ |>.mpr (hd ?_)
    rw [map_zero]
    simpa [hi hin] using maps_invisible hp hv

lemma VarAt.ker_eq_bot (h : M.VarAt obs x inj) (hi : inj)
    (hf : ∀ᶠ y in 𝓝 x, Branch obs F y) : ker F x = ⊥ := by
  rcases varAt_iff.mp h with h | ⟨G,hg,b⟩
  · have := hf.self_of_nhds.2.symm.trans h.self_of_nhds
    exact False.elim ((Set.Nonempty.ne_empty ⟨_,(F x).mem_obs⟩) this)
  exact (Branch.ker_eq hf hg).trans (b hi)

lemma lift_convex (ou : IsOpen U) (cu : Convex ℝ U)
    {a : E → Prop} (h : ∀ y ∈ U, M.VarAt obs y (a y))
    (hx : x ∈ U) {β : Fil V} (hβ : β ∈ obs x) :
    ∃ F : E → Flag M, (F x).fil = β ∧ ∀ y ∈ U, Branch obs F y := by
  apply Branch.continuation ou cu _ hx hβ
  let S := {y | obs y = ∅}
  have loc y (hy : y ∈ U) := varAt_iff.mp (h y hy)
  have cover : U ⊆ interior Sᶜ ∪ interior S := by
    intro y hy
    rcases loc y hy with hz|⟨G,hg,_⟩
    · exact Or.inr (mem_interior_iff_mem_nhds.mpr hz)
    left
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hg] with z hz
    change obs z ≠ ∅
    rw [hz.2]
    exact Set.Nonempty.ne_empty ⟨_,(G z).mem_obs⟩
  rcases cu.isPreconnected.subset_or_subset isOpen_interior isOpen_interior
    (disjoint_compl_left.mono interior_subset interior_subset) cover with u|u
  · intro y hy
    rcases loc y hy with hz|⟨G,hg,_⟩
    · exact (interior_subset (u hy) hz.self_of_nhds).elim
    exact ⟨G,hg⟩
  · have s : obs x = ∅ := show x ∈ S from interior_subset (u hx)
    rw [s] at hβ; exact hβ.elim

end Model

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
