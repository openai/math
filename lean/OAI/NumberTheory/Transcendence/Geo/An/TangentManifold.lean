module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.Geo.An.Tangent
public import OAI.NumberTheory.Transcendence.Geo.An.IFT

/-!
# Manifold tangent spaces

Chart invariance, dimension, realization by curves, and derivative criteria.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Filter Topology Function

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
  [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]
  {x : X} {y : Y} {z : Z} {f : X → Y}
  {m n : ℕ}

lemma HolImmersionAt.injective_dHol (h : HolImmersionAt f x) : Injective (dHol f x) := by
  obtain ⟨g, hg, e⟩ := h.exists_retract
  exact (dHol'_leftInverse hg h.holAt e rfl e.eq_of_nhds).injective

lemma HolIsoAt.bijective_dHol (h : HolIsoAt f x) : Bijective (dHol f x) := by
  obtain ⟨g, hg, e, e'⟩ := h.exists_inverse
  exact ⟨h.holImmersionAt.injective_dHol,
    (dHol'_leftInverse h.holAt hg e' e.eq_of_nhds rfl).rightInverse.surjective⟩

def HolIsoAt.tgEquiv (h : HolIsoAt f x) : Tg x ≃ₗ[ℂ] Tg (f x) :=
  LinearEquiv.ofBijective _ h.bijective_dHol

@[simp] lemma HolIsoAt.tgEquiv_apply (h : HolIsoAt f x) (v : Tg x) :
    h.tgEquiv v = dHol f x v := rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [Plots E] [IsHolModel E] [FiniteDimensional ℂ E]

def RegChart.derEquiv (e : Chart X E) (hx : x ∈ e.source) : Tg x ≃ₗ[ℂ] E :=
  (e.holIsoAt hx).tgEquiv.trans (tgModel _)

@[simp] lemma RegChart.derEquiv_apply (e : Chart X E) (hx : x ∈ e.source) (v : Tg x) :
    e.derEquiv hx v = derHol e x v := rfl

lemma RegChart.derEquiv_symm_apply (e : Chart X E) (hx : x ∈ e.source) (d : E) :
    (e.derEquiv hx).symm d = dHol' e.symm (e.left_inv hx) ((tgModel _).symm d) := by
  apply (e.derEquiv hx).injective
  rw [LinearEquiv.apply_symm_apply, e.derEquiv_apply, ← tgModel_dHol]
  have hy := e.map_source hx
  have h := dHol'_leftInverse (e.regAt hx) (e.symm_regAt hy)
    (e.eventually_right_inv hy) (e.left_inv hx) rfl
  rw [dHol'_rfl] at h
  rw [h, LinearEquiv.apply_symm_apply]

lemma HasDim.finite_tg (hx : HasDim x m) : FiniteDimensional ℂ (Tg x) :=
  let ⟨e, he⟩ := hx
  (e.derEquiv he).symm.finiteDimensional

lemma HasDim.finrank_tg (hx : HasDim x m) : Module.finrank ℂ (Tg x) = m := by
  obtain ⟨e, he⟩ := hx
  simp [(e.derEquiv he).finrank_eq, Cn]

instance [CManifold X] : FiniteDimensional ℂ (Tg x) := (hasDim_cdim x).finite_tg

lemma finrank_tg [CManifold X] (x : X) : Module.finrank ℂ (Tg x) = cdim x :=
  (hasDim_cdim x).finrank_tg

lemma HolIsoAt.of_bijective_dHol_of_hasDim (hx : HasDim x m) (hy : HasDim (f x) n)
    (hf : HolAt f x) (hd : Bijective (dHol f x)) : HolIsoAt f x := by
  obtain ⟨e, he⟩ := hx
  obtain ⟨g, hg⟩ := hy
  apply ((g.holIsoAt hg).postcomp_iff hf.continuousAt).mp
  let h := fun t => g (f t)
  have hh : HolAt h x := (g.regAt hg).comp hf
  have dh : Bijective (dHol h x) := by
    unfold h
    rw [dHol_comp (g.regAt hg) hf]
    exact (g.holIsoAt hg).bijective_dHol.comp hd
  rw [← e.left_inv he] at hh dh ⊢
  have hb := e.symm.holIsoAt (e.map_source he)
  apply hb.comp_iff.mp
  have hm : HolAt (fun t => h (e.symm t)) (e x) := hh.comp hb.holAt
  apply of_fderiv_bijective hm
  rw [← bijective_dHol_iff_fderiv hm, dHol_comp hh hb.holAt]
  exact dh.comp hb.bijective_dHol

lemma HolIsoAt.of_bijective_dHol [CManifold X] [CManifold Y]
    (hf : HolAt f x) (hd : Bijective (dHol f x)) : HolIsoAt f x :=
  of_bijective_dHol_of_hasDim (hasDim_cdim _) (hasDim_cdim _) hf hd

lemma holIsoAt_iff_dHol [CManifold X] [CManifold Y] :
    HolIsoAt f x ↔ HolAt f x ∧ Bijective (dHol f x) :=
  ⟨fun h => ⟨h.holAt, h.bijective_dHol⟩, fun h => .of_bijective_dHol h.1 h.2⟩

section realize

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {l : V →ₗ[ℂ] Tg x}

private lemma realize_test (hl : Injective l) (g : V →ₗ[ℂ] ℂ) :
    ∃ u, HolAt u x ∧ ∀ v : V, (l v).eval u = g v := by
  let L : HolOs x →ₗ[ℂ] Module.Dual ℂ V :=
    { toFun a := (RingHom.Tangent.eval a).comp l
      map_add' a b := LinearMap.ext fun v => map_add (l v) a b
      map_smul' c a := LinearMap.ext fun v => by
        change (l v) (c • a) = c * (l v) a
        rw [Algebra.smul_def, (l v).leibniz, (l v).base]
        simp
        exact Or.inl rfl }
  have h : (LinearMap.range L).dualCoannihilator = ⊥ := by
    refine le_bot_iff.mp fun v hv => ?_
    change v = 0
    apply hl
    rw [map_zero]
    exact RingHom.Tangent.ext fun a =>
      (Submodule.mem_dualCoannihilator _).mp hv (L a) ⟨a,rfl⟩
  have hg : g ∈ LinearMap.range L := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range L), h]
    simp
  obtain ⟨a,rfl⟩ := hg
  refine ⟨a.rep,a.holAt_rep, fun v => ?_⟩
  rw [Tg.eval, a.holGerm_rep]
  rfl

private lemma realize_pi (hl : Injective l) {ι : Type} [Fintype ι]
    (g : V →ₗ[ℂ] (ι → ℂ)) (p : ι → ℂ) :
    ∃ u, HolAt u x ∧ u x = p ∧ ∀ v : V, derHol u x (l v) = g v := by
  choose u hu he using fun i : ι => realize_test hl ((LinearMap.proj i).comp g)
  let w t i := u i t + (p i - u i x)
  have hw : HolAt w x := regAt_pi.mpr fun i => (hu i).add regAt_const
  refine ⟨w, hw, funext fun i => by simp [w], fun v => funext fun i => ?_⟩
  rw [derHol_apply hw, derHol_scalar]
  simp only [w]
  rw [(l v).eval_add (hu i) regAt_const, (l v).eval_const, add_zero, he]
  rfl

/-- Realize prescribed tangent values on a finite-dimensional tangent subspace. -/
lemma HasDim.realize_subspace (hy : HasDim y n) (hl : Injective l) (g : V →ₗ[ℂ] Tg y) :
    ∃ (f : X → Y) (e : f x = y), HolAt f x ∧ ∀ v, dHol' f e (l v) = g v := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨u, hu, he, hd⟩ := realize_pi hl ((c.derEquiv hc).toLinearMap.comp g) (c y)
  have hs := c.symm_regAt (c.map_source hc)
  refine ⟨fun t => c.symm (u t), (congrArg c.symm he).trans (c.left_inv hc),
    (he.symm ▸ hs : HolAt c.symm (u x)).comp hu, fun v => ?_⟩
  rw [← dHol'_dHol' hs hu he (c.left_inv hc), dHol'_eq u he,
    ← c.derEquiv_symm_apply hc, hd]
  exact (c.derEquiv hc).symm_apply_apply (g v)

end realize

lemma HasDim.realize [FiniteDimensional ℂ (Tg x)] (hy : HasDim y n) (g : Tg x →ₗ[ℂ] Tg y) :
    ∃ (f : X → Y) (e : f x = y), HolAt f x ∧ dHol' f e = g := by
  obtain ⟨f,e,hf,h⟩ := hy.realize_subspace (l := LinearMap.id) injective_id g
  exact ⟨f,e,hf,LinearMap.ext h⟩

lemma realize_derHol [FiniteDimensional ℂ (Tg x)] (l : Tg x →ₗ[ℂ] E) (a : E) :
    ∃ f, HolAt f x ∧ f x = a ∧ derHol f x = l := by
  obtain ⟨f,e,hf,h⟩ := (hasDim_cdim a).realize ((tgModel a).symm.toLinearMap.comp l)
  refine ⟨f,hf,e,LinearMap.ext fun v => ?_⟩
  rw [← tgModel_dHol' f e, h]
  exact (tgModel a).apply_symm_apply _

lemma HolImmersionAt.of_injective_dHol_of_hasDim (hx : HasDim x m)
    (hf : HolAt f x) (hd : Injective (dHol f x)) : HolImmersionAt f x := by
  have := hx.finite_tg
  obtain ⟨g,e,hg,he⟩ := hx.realize_subspace hd LinearMap.id
  have idiff : dHol' (g ∘ f) e = LinearMap.id := by
    rw [dHol'_comp hg hf rfl e]
    exact LinearMap.ext he
  refine .of_comp hg hf (HolIsoAt.of_bijective_dHol_of_hasDim (n := m) hx ?_ (hg.comp hf) ?_).holImmersionAt
  · exact (show (g ∘ f) x = x from e).symm ▸ hx
  · rw [← bijective_dHol'_iff (g ∘ f) (x := x) (y := x) e, idiff]
    exact bijective_id

lemma HolImmersionAt.of_injective_dHol [CManifold X]
    (hf : HolAt f x) (hd : Injective (dHol f x)) : HolImmersionAt f x :=
  of_injective_dHol_of_hasDim (hasDim_cdim _) hf hd

lemma holImmersionAt_iff_dHol [CManifold X] :
    HolImmersionAt f x ↔ HolAt f x ∧ Injective (dHol f x) :=
  ⟨fun h => ⟨h.holAt, h.injective_dHol⟩, fun h => .of_injective_dHol h.1 h.2⟩

/-! ## Curve velocities -/

def holVelocity' (p : ℂ → X) {a : ℂ} (e : p a = x) : Tg x :=
  dHol' p e ((tgModel _).symm 1)

def holVelocity (p : ℂ → X) (a : ℂ) : Tg (p a) := holVelocity' p rfl

section curve

variable {p : ℂ → X} {a : ℂ}

lemma holVelocity_eval (hp : HolAt p a) {u : X → ℂ} (hu : HolAt u (p a)) :
    (holVelocity p a).eval u = deriv (u ∘ p) a := by
  rw [holVelocity, holVelocity', dHol'_eval hp _ _ hu,
    tgModel_symm_eval _ (hu.comp hp), fderiv_apply_one_eq_deriv]

lemma holVelocity'_eval (hp : HolAt p a) (e : p a = x) {u : X → ℂ} (hu : HolAt u x) :
    (holVelocity' p e).eval u = deriv (u ∘ p) a := by subst x; exact holVelocity_eval hp hu

lemma dHol_holVelocity (hf : HolAt f (p a)) (hp : HolAt p a) :
    dHol f (p a) (holVelocity p a) = holVelocity (fun t => f (p t)) a :=
  dHol_dHol hf hp _

lemma dHol'_holVelocity' (hf : HolAt f x) (hp : HolAt p a) (ep : p a = x) (ef : f x = y) :
    dHol' f ef (holVelocity' p ep) = holVelocity' (a := a) (fun t => f (p t)) (by rw [ep, ef]) :=
  dHol'_dHol' hf hp ep ef _

lemma derHol_holVelocity {g : X → E} (hg : HolAt g (p a)) (hp : HolAt p a) :
    derHol g (p a) (holVelocity p a) = deriv (fun t => g (p t)) a := by
  have h : HolAt (fun t => g (p t)) a := hg.comp hp
  rw [holVelocity, holVelocity', dHol'_rfl, derHol_dHol hg hp,
    derHol_tgModel_symm h, fderiv_apply_one_eq_deriv]

lemma derHol_holVelocity' {g : X → E} (hg : HolAt g x) (hp : HolAt p a) (e : p a = x) :
    derHol g x (holVelocity' p e) = deriv (fun t => g (p t)) a := by
  subst x; exact derHol_holVelocity hg hp

lemma HasDim.exists_holVelocity (hx : HasDim x m) (v : Tg x) (a : ℂ) :
    ∃ (p : ℂ → X) (e : p a = x), HolAt p a ∧ holVelocity' p e = v := by
  obtain ⟨p,e,hp,h⟩ := hx.realize ((LinearMap.toSpanSingleton ℂ _ v).comp (tgModel a).toLinearMap)
  refine ⟨p,e,hp,?_⟩
  rw [holVelocity', h, LinearMap.comp_apply]
  simp

lemma Tg.exists_holVelocity [CManifold X] (v : Tg x) (a : ℂ) :
    ∃ (p : ℂ → X) (e : p a = x), HolAt p a ∧ holVelocity' p e = v :=
  (hasDim_cdim x).exists_holVelocity v a

end curve

/-! ## Products -/

namespace Tg

def fst {p : X × Y} : Tg p →ₗ[ℂ] Tg p.1 := dHol Prod.fst p

def snd {p : X × Y} : Tg p →ₗ[ℂ] Tg p.2 := dHol Prod.snd p

-- Use explicit `fst v` (`fst` as a linear map has no tangent argument).

def split (p : X × Y) : Tg p →ₗ[ℂ] Tg p.1 × Tg p.2 := fst.prod snd

lemma fst_dHol {f : X → Y × Z} (hf : HolAt f x) (v : Tg x) :
    fst (dHol f x v) = dHol (fun t => (f t).1) x v :=
  dHol_dHol regAt_fst hf v

lemma snd_dHol {f : X → Y × Z} (hf : HolAt f x) (v : Tg x) :
    snd (dHol f x v) = dHol (fun t => (f t).2) x v :=
  dHol_dHol regAt_snd hf v

lemma split_dHol_prodMk {g : X → Z} (hf : HolAt f x) (hg : HolAt g x) (v : Tg x) :
    split (f x, g x) (dHol (fun t => (f t, g t)) x v) = (dHol f x v, dHol g x v) :=
  Prod.ext (fst_dHol (hf.prodMk hg) v) (snd_dHol (hf.prodMk hg) v)

def prod (v : Tg x) (w : Tg y) : Tg (x,y) :=
  dHol (fun t => (t,y)) x v + dHol (fun t => (x,t)) y w

@[simp] lemma split_prod (v : Tg x) (w : Tg y) :
    split (x,y) (v.prod w) = (v,w) := by
  rw [prod, map_add,
    split_dHol_prodMk (f := fun t => t) regAt_id regAt_const,
    split_dHol_prodMk (g := fun t => t) regAt_const regAt_id]
  simp

@[simp] lemma fst_prod (v : Tg x) (w : Tg y) : fst (v.prod w) = v :=
  congrArg Prod.fst (split_prod v w)

@[simp] lemma snd_prod (v : Tg x) (w : Tg y) : snd (v.prod w) = w :=
  congrArg Prod.snd (split_prod v w)

lemma split_surjective (p : X × Y) : Surjective (split p) :=
  fun ⟨v,w⟩ => ⟨_,split_prod v w⟩

lemma split_bijective_of_hasDim {p : X × Y} (hx : HasDim p.1 m) (hy : HasDim p.2 n) :
    Bijective (split p) := by
  have h : HasDim p (m+n) := hx.prod hy
  have := h.finite_tg
  have := hx.finite_tg
  have := hy.finite_tg
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mpr (split_surjective p),
    split_surjective p⟩
  rw [Module.finrank_prod, h.finrank_tg, hx.finrank_tg, hy.finrank_tg]

variable [CManifold X] [CManifold Y]

lemma split_bijective (p : X × Y) : Bijective (split p) :=
  split_bijective_of_hasDim (hasDim_cdim _) (hasDim_cdim _)

lemma prod_ext {p : X × Y} {v w : Tg p} (h : fst v = fst w) (k : snd v = snd w) :
    v = w := (split_bijective p).1 (Prod.ext h k)

@[simp] lemma prod_fst_snd {p : X × Y} (v : Tg p) :
    prod (fst v) (snd v) = v := (split_bijective p).1 (split_prod ..)

end Tg

lemma dHol_prodMk [CManifold Y] [CManifold Z]
    {g : X → Z} (hf : HolAt f x) (hg : HolAt g x) (v : Tg x) :
    dHol (fun t => (f t, g t)) x v = (dHol f x v).prod (dHol g x v) := by
  apply (Tg.split_bijective (f x,g x)).1
  rw [Tg.split_dHol_prodMk hf hg, Tg.split_prod]

/-! ## Submersion chart -/

lemma HolIsoAt.of_immersion_of_hasDim (hx : HasDim x m) (hy : HasDim (f x) m)
    (h : HolImmersionAt f x) : HolIsoAt f x := by
  have := hx.finite_tg
  have := hy.finite_tg
  exact of_bijective_dHol_of_hasDim hx hy h.holAt
    ⟨h.injective_dHol, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hx.finrank_tg.trans hy.finrank_tg.symm)).mp h.injective_dHol⟩

lemma HasDim.finrank_ker_dHol (hx : HasDim x m) (hy : HasDim (f x) n)
    (hd : Surjective (dHol f x)) :
    n + Module.finrank ℂ (LinearMap.ker (dHol f x)) = m := by
  have := hx.finite_tg
  have h := (dHol f x).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr hd, finrank_top, hy.finrank_tg, hx.finrank_tg] at h

lemma HasDim.exists_split (hx : HasDim x m) (hy : HasDim (f x) n)
    (hf : HolAt f x) (hd : Surjective (dHol f x)) :
    ∃ g : X → Cn (m - n), g x = 0 ∧ HolIsoAt (fun t => (f t, g t)) x := by
  have := hx.finite_tg
  have rk := hx.finrank_ker_dHol hy hd
  obtain ⟨l⟩ : Nonempty ((LinearMap.ker (dHol f x)) ≃ₗ[ℂ] Cn (m - n)) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp [Cn]; omega)
  obtain ⟨d, ed⟩ := l.toLinearMap.exists_extend
  obtain ⟨g,hg,hg0,dg⟩ := realize_derHol d 0
  have dim := hy.prod (pureDim_cn _ (g x))
  rw [Nat.add_sub_of_le (by omega)] at dim
  refine ⟨g,hg0, .of_immersion_of_hasDim hx dim
    (.of_injective_dHol_of_hasDim hx (hf.prodMk hg) ?_)⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hv' := congrArg (Tg.split (f x,g x)) hv
  rw [Tg.split_dHol_prodMk hf hg, map_zero] at hv'
  have hvf : dHol f x v = 0 := congrArg Prod.fst hv'
  have hvg : dHol g x v = 0 := congrArg Prod.snd hv'
  have e : l ⟨v, hvf⟩ = d v := DFunLike.congr_fun ed.symm _
  rw [← dg, ← tgModel_dHol, hvg, map_zero] at e
  exact congrArg Subtype.val (l.injective (e.trans (map_zero l).symm))

lemma HasDim.exists_split_chart (hx : HasDim x m) (hy : HasDim (f x) n)
    (hf : HolAt f x) (hd : Surjective (dHol f x)) :
    ∃ e : Chart X (Y × Cn (m - n)), x ∈ e.source ∧ (e x).2 = 0 ∧ ∀ t, (e t).1 = f t :=
  let ⟨_, h0, h⟩ := hx.exists_split hy hf hd
  let ⟨e, hx, eq⟩ := h.exists_chart
  ⟨e,hx,(congrArg Prod.snd (congrFun eq x)).trans h0,
    fun t => congrArg Prod.fst (congrFun eq t)⟩

section fiber

variable {s : Set X} {p : s}

/-- Restrict split coordinates to a slice (even without manifold hypotheses). -/
lemma holIsoAt_slice {g : X → Z} (h : HolIsoAt (fun t => (f t, g t)) p.val)
    (hs : ∀ᶠ t in 𝓝 p.val, t ∈ s ↔ f t = f p.val) :
    HolIsoAt (fun t : s => g t.val) p := by
  classical
  obtain ⟨u,hu,l,r⟩ := h.exists_inverse
  have hg : HolAt g p.val := regAt_snd.comp h.holAt
  let U z := u (f p.val, z)
  have hU : HolAt U (g p.val) := hu.comp (regAt_const.prodMk regAt_id)
  have hUp : U (g p.val) = p.val := l.eq_of_nhds
  have hZ : ∀ᶠ z in 𝓝 (g p.val), U z ∈ s ∧ g (U z) = z := by
    have tt : Tendsto U (𝓝 (g p.val)) (𝓝 p.val) :=
      hU.continuousAt.tendsto.trans_eq (congrArg nhds hUp)
    filter_upwards [tt.eventually hs,
      (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually r] with z hz he
    exact ⟨hz.mpr (congrArg Prod.fst he), congrArg Prod.snd he⟩
  let v z := if h : U z ∈ s then (⟨U z,h⟩ : s) else p
  have ev : U =ᶠ[𝓝 (g p.val)] fun z => (v z).val :=
    hZ.mono fun _ hz => by simp [v, hz.1]
  refine ⟨hg.comp regAt_subtype_val, v, regAt_subtype.mpr (hU.congr ev), ?_, ?_⟩
  · have hval : Tendsto Subtype.val (𝓝 p) (𝓝 p.val) := continuous_subtype_val.continuousAt
    filter_upwards [hval.eventually hs, hval.eventually l,
      (hg.continuousAt.tendsto.comp hval).eventually ev] with q hq eq e
    apply Subtype.ext
    refine e.symm.trans ?_
    change u (f p.val, g q.val) = _
    rw [← hq.mp q.2]
    exact eq
  · filter_upwards [ev, hZ] with z he hz
    exact (congrArg g he.symm).trans hz.2

lemma fiber_dHol_val_le (hf : HolAt f p.val)
    (hs : ∀ᶠ t in 𝓝 p.val, t ∈ s → f t = f p.val) :
    LinearMap.range (dHol Subtype.val p) ≤ LinearMap.ker (dHol f p.val) := by
  rintro _ ⟨v,rfl⟩
  have h : (fun t : s => f t.val) =ᶠ[𝓝 p] (fun _ => f p.val) :=
    ((continuous_subtype_val.tendsto p).eventually hs).mono fun t ht => ht t.2
  rw [LinearMap.mem_ker, dHol_dHol hf regAt_subtype_val]
  have e := dHol'_congr h (e := rfl) (e' := rfl)
  rw [dHol'_rfl, dHol'_rfl, dHol_const] at e
  rw [e]; rfl

lemma HasDim.fiber (hx : HasDim p.val m) (hy : HasDim (f p.val) n)
    (hf : HolAt f p.val) (hd : Surjective (dHol f p.val))
    (hs : ∀ᶠ t in 𝓝 p.val, t ∈ s ↔ f t = f p.val) :
    HasDim p (m - n) ∧ HolImmersionAt Subtype.val p ∧
      LinearMap.range (dHol Subtype.val p) = LinearMap.ker (dHol f p.val) := by
  obtain ⟨g,_,hg⟩ := hx.exists_split hy hf hd
  have hi := holIsoAt_slice hg hs
  have hp := hi.hasDim_iff.mpr (pureDim_cn _ _)
  have hm : HolImmersionAt Subtype.val p :=
    .of_comp (g := g) (regAt_snd.comp hg.holAt) regAt_subtype_val hi.holImmersionAt
  have := hx.finite_tg
  refine ⟨hp,hm,Submodule.eq_of_le_of_finrank_eq
    (fiber_dHol_val_le hf (hs.mono fun _ h => h.mp)) ?_⟩
  rw [LinearMap.finrank_range_of_inj hm.injective_dHol, hp.finrank_tg]
  have := hx.finrank_ker_dHol hy hd
  omega

end fiber

end OAI.NumberTheory.Transcendence.Analytic
