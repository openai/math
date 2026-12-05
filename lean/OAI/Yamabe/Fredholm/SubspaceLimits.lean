module
public import OAI.Yamabe.Fredholm.ProductOrientation
public import OAI.Yamabe.Fredholm.KernelOrientation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.LocallyConvex.HahnBanach

namespace OAI

/-!
# Continuity of orientations in finite-dimensional subspaces

* `LinearOrientation.eventually_fmap`: pushforwards on orientations are locally constant.
* `SubspaceFrame.eventually_fmap_eq`: two converging charts for the same subspaces
  agree on orientations eventually.
* `SubspaceLimit.eventually_sdiv`: two converging orientations have eventually
  constant ratio.
* `SubspaceLimit.of_frame`, `SubspaceLimit.fmap`, `SubspaceLimit.fmap_prod`: framing, transport and products.
-/

public section

namespace Yamabe.Fredholm

open Module Filter Function
open scoped Topology

variable {X : Type*} {l : Filter X}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace LinearOrientation

private theorem det_cont {n : ℕ} (b : Basis (Fin n) ℝ E) : Continuous b.det := by
  have := Module.Finite.of_basis b
  simp_rw [show ⇑b.det = fun v => (b.toMatrix v).det from funext (b.det_apply)]
  apply Continuous.matrix_det
  refine continuous_matrix fun i j => ?_
  simp only [Basis.toMatrix_apply]
  exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

theorem eventually_basis {n : ℕ} {bs : X → Basis (Fin n) ℝ E} {b : Basis (Fin n) ℝ E}
    (h : ∀ i, Tendsto (fun x => bs x i) l (𝓝 (b i))) :
    ∀ᶠ x in l, basis (bs x) = basis b := by
  simp_rw [basis_eq_iff b]
  exact ((det_cont b).tendsto b |>.comp (tendsto_pi_nhds.mpr h)).eventually
    (lt_mem_nhds (by rw [b.det_self]; exact zero_lt_one))

theorem eventually_fmap_id [FiniteDimensional ℝ E] {fs : X → (E →ₗ[ℝ] E)}
    (h : ∀ v, Tendsto (fun x => fs x v) l (𝓝 v)) :
    ∀ᶠ x in l, Bijective (fs x) ∧ fmap (fs x) = .refl _ := by
  let b := finBasis ℝ E
  have hd : Tendsto (fun x => b.det (fs x ∘ b)) l (𝓝 (b.det b)) :=
    ((det_cont b).tendsto b).comp
      (show Tendsto (fun x => fs x ∘ b) _ _ from tendsto_pi_nhds.mpr (fun i => h _))
  simp only [b.det_comp, b.det_self, mul_one] at hd
  filter_upwards [hd.eventually (lt_mem_nhds zero_lt_one)] with x hx
  have hinj : Injective (fs x) := LinearMap.ker_eq_bot.mp
    (by_contra fun hn => hx.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn))
  have bij : Bijective (fs x) := ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨bij, SignEquiv.ext fun o => (fmap_eq_iff bij o).mpr hx⟩

theorem eventually_fmap [FiniteDimensional ℝ E] {fs : X → (E →ₗ[ℝ] F)} {f : E →ₗ[ℝ] F}
    (h : ∀ v, Tendsto (fun x => fs x v) l (𝓝 (f v))) (hf : Bijective f) :
    ∀ᶠ x in l, Bijective (fs x) ∧ fmap (fs x) = fmap f := by
  let e := LinearEquiv.ofBijective f hf
  have : FiniteDimensional ℝ F := e.finiteDimensional
  let gs x := (fs x).comp e.symm.toLinearMap
  have hg (v) : Tendsto (fun x => gs x v) l (𝓝 v) := by
    simpa only [show f (e.symm v) = v from e.apply_symm_apply v] using! h (e.symm v)
  filter_upwards [eventually_fmap_id hg] with x hx
  rw [show fs x = (gs x).comp f by
    refine LinearMap.ext fun v => ?_
    exact congrArg (fs x) (e.symm_apply_apply v).symm]
  refine ⟨hx.1.comp hf, ?_⟩
  ext o
  rw [fmap_comp_apply hx.1 hf, hx.2, SignEquiv.refl_apply]

theorem eventually_map [FiniteDimensional ℝ E] {es : X → (E ≃ₗ[ℝ] F)} {e : E ≃ₗ[ℝ] F}
    (h : ∀ v, Tendsto (fun x => es x v) l (𝓝 (e v))) :
    ∀ᶠ x in l, map (es x) = map e := by
  filter_upwards [eventually_fmap (fs := fun x => (es x).toLinearMap) h e.bijective] with x hx
  simpa using hx.2

end LinearOrientation

variable {Ks : X → Submodule ℝ E} {K : Submodule ℝ E}
  {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace SubspaceFrame

theorem eventually_dim (c : SubspaceFrame l Ks K) :
    ∀ᶠ x in l, FiniteDimensional ℝ (Ks x) ∧ finrank ℝ (Ks x) = finrank ℝ K := by
  have := c.finite_dimensional
  filter_upwards [c.bijective] with x hx
  let e := LinearEquiv.ofBijective _ hx
  exact ⟨e.finiteDimensional, e.finrank_eq.symm⟩

theorem eventually_readout (c : SubspaceFrame l Ks K)
    {rs : ∀ x, (Ks x) →ₗ[ℝ] F} {r : K →ₗ[ℝ] F} (hr : Bijective r)
    (lim : ∀ (vs : ∀ x, Ks x) (v : K),
      Tendsto (fun x => (vs x : E)) l (𝓝 (v : E)) →
      Tendsto (fun x => rs x (vs x)) l (𝓝 (r v))) :
    ∀ᶠ x in l, Bijective (rs x) ∧
      (LinearOrientation.fmap (c.map x)).trans (LinearOrientation.fmap (rs x)) = LinearOrientation.fmap r := by
  have := c.finite_dimensional
  filter_upwards [c.bijective, LinearOrientation.eventually_fmap (fs := fun x => (rs x).comp (c.map x))
    (fun v => lim _ _ (c.converges v)) hr] with x hc hx
  have hb : Bijective (rs x) := (hc.of_comp_iff _).mp hx.1
  exact ⟨hb, by rw [← LinearOrientation.fmap_comp hb hc, hx.2]⟩

/-- Any other maps converging to the inclusion are eventually bijective
with the same transport as the chart. -/
theorem eventually_fmap (c : SubspaceFrame l Ks K)
    {fs : ∀ x, K →ₗ[ℝ] Ks x}
    (lim : ∀ v : K, Tendsto (fun x => (fs x v : E)) l (𝓝 (v : E))) :
    ∀ᶠ x in l, Bijective (fs x) ∧ LinearOrientation.fmap (fs x) = LinearOrientation.fmap (c.map x) := by
  have := c.finite_dimensional
  obtain ⟨r, hr⟩ := Submodule.ClosedComplemented.of_finiteDimensional K
  let rs x := r.toLinearMap.comp (Ks x).subtype
  have h (vs : ∀ x, Ks x) (v : K) (hv : Tendsto (fun x => (vs x : E)) l (𝓝 (v : E))) :
      Tendsto (fun x => rs x (vs x)) l (𝓝 v) := by
    simpa only [hr] using! (r.continuous.tendsto _).comp hv
  filter_upwards [c.eventually_readout (r := LinearMap.id) bijective_id h,
    LinearOrientation.eventually_fmap_id (fs := fun x => (rs x).comp (fs x))
      (fun v => h _ _ (lim v))] with x hc hx
  have hb := (hc.1.of_comp_iff' (fs x)).mp hx.1
  refine ⟨hb, SignEquiv.ext fun a => ?_⟩
  apply (LinearOrientation.fmap (rs x)).injective
  rw [← LinearOrientation.fmap_comp_apply hc.1 hb, hx.2, ← SignEquiv.trans_apply, hc.2, LinearOrientation.fmap_id]

theorem eventually_fmap_eq (c d : SubspaceFrame l Ks K) :
    ∀ᶠ x in l, LinearOrientation.fmap (c.map x) = LinearOrientation.fmap (d.map x) :=
  (d.eventually_fmap c.converges).mono fun _ h => h.2

end SubspaceFrame

namespace SubspaceLimit

variable {os ps : ∀ x, LinearOrientation (Ks x)} {o p : LinearOrientation K}

theorem fd (ho : SubspaceLimit l Ks os K o) : FiniteDimensional ℝ K :=
  ho.choose.finite_dimensional

theorem eventually_dim (ho : SubspaceLimit l Ks os K o) :
    ∀ᶠ x in l, FiniteDimensional ℝ (Ks x) ∧ finrank ℝ (Ks x) = finrank ℝ K :=
  ho.choose.eventually_dim

theorem congr (ho : SubspaceLimit l Ks os K o) (h : ∀ᶠ x in l, os x = ps x) :
    SubspaceLimit l Ks ps K o := by
  obtain ⟨c, hc⟩ := ho
  exact ⟨c, (hc.and h).mono fun _ hx => hx.1.trans hx.2⟩

theorem eventually_eq (ho : SubspaceLimit l Ks os K o) (c : SubspaceFrame l Ks K) :
    ∀ᶠ x in l, LinearOrientation.fmap (c.map x) o = os x := by
  obtain ⟨d, hd⟩ := ho
  filter_upwards [hd, c.eventually_fmap_eq d] with x hx he
  rw [he, hx]

theorem eventually_sdiv (ho : SubspaceLimit l Ks os K o) (hp : SubspaceLimit l Ks ps K p) :
    ∀ᶠ x in l, os x /ₛ ps x = o /ₛ p := by
  obtain ⟨c, hc⟩ := ho
  filter_upwards [hc, hp.eventually_eq c] with x hx hy
  rw [← hx, ← hy, SignEquiv.sdiv_apply]

theorem smul (s : ℤˣ) (ho : SubspaceLimit l Ks os K o) :
    SubspaceLimit l Ks (fun x => s • os x) K (s • o) := by
  obtain ⟨c, hc⟩ := ho
  exact ⟨c, hc.mono fun _ hx => by rw [SignEquiv.map_smul, hx]⟩

theorem iff_eventually_sdiv (hp : SubspaceLimit l Ks ps K p) :
    SubspaceLimit l Ks os K o ↔ ∀ᶠ x in l, os x /ₛ ps x = o /ₛ p := by
  refine ⟨fun h => h.eventually_sdiv hp, fun h => ?_⟩
  have hh := hp.smul (o /ₛ p)
  rw [sdiv_smul] at hh
  exact hh.congr (h.mono fun _ hx => ((eq_smul_iff_sdiv_eq ..).mpr hx).symm)

theorem comp (ho : SubspaceLimit l Ks os K o)
    {Y : Type*} {g : Y → X} {k : Filter Y} (hg : Tendsto g k l) :
    SubspaceLimit k (fun y => Ks (g y)) (fun y => os (g y)) K o := by
  obtain ⟨c, hc⟩ := ho
  exact ⟨⟨c.finite_dimensional, fun y => c.map (g y), hg.eventually c.bijective, fun v => (c.converges v).comp hg⟩,
    hg.eventually hc⟩

theorem eventually_readout (ho : SubspaceLimit l Ks os K o)
    {rs : ∀ x, (Ks x) →ₗ[ℝ] F} {r : K →ₗ[ℝ] F} (hr : Bijective r)
    (lim : ∀ (vs : ∀ x, Ks x) (v : K),
      Tendsto (fun x => (vs x : E)) l (𝓝 (v : E)) →
      Tendsto (fun x => rs x (vs x)) l (𝓝 (r v))) :
    ∀ᶠ x in l, Bijective (rs x) ∧ LinearOrientation.fmap (rs x) (os x) = LinearOrientation.fmap r o := by
  obtain ⟨c, hc⟩ := ho
  filter_upwards [hc, c.eventually_readout hr lim] with x hx hr
  exact ⟨hr.1, by rw [← hx, ← SignEquiv.trans_apply, hr.2]⟩

theorem const [FiniteDimensional ℝ K] (o : LinearOrientation K) :
    SubspaceLimit l (fun _ => K) (fun _ => o) K o := by
  refine ⟨⟨inferInstance, fun _ => .id, Eventually.of_forall fun _ => bijective_id,
    fun _ => tendsto_const_nhds⟩, Eventually.of_forall fun _ => ?_⟩
  change LinearOrientation.fmap LinearMap.id o = o
  simp

/-- A converging frame gives converging orientations. -/
theorem of_frame [FiniteDimensional ℝ V]
    {fs : ∀ x, V →ₗ[ℝ] Ks x} {f : V →ₗ[ℝ] K}
    (hs : ∀ᶠ x in l, Bijective (fs x)) (hf : Bijective f)
    (lim : ∀ v, Tendsto (fun x => (fs x v : E)) l (𝓝 (f v : E))) (a : LinearOrientation V) :
    SubspaceLimit l Ks (fun x => LinearOrientation.fmap (fs x) a) K (LinearOrientation.fmap f a) := by
  let e := LinearEquiv.ofBijective f hf
  let c : SubspaceFrame l Ks K :=
    { finite_dimensional := e.finiteDimensional
      map := fun x => (fs x).comp e.symm.toLinearMap
      bijective := hs.mono fun _ hx => hx.comp e.symm.bijective
      converges := fun v => by
        simpa only [show f (e.symm v) = v from e.apply_symm_apply v] using! lim (e.symm v) }
  refine ⟨c, hs.mono fun x hx => ?_⟩
  rw [LinearOrientation.fmap_of_bijective hf]
  change LinearOrientation.fmap ((fs x).comp e.symm.toLinearMap) (LinearOrientation.map e a) = _
  rw [LinearOrientation.fmap_comp_apply hx e.symm.bijective, LinearOrientation.fmap_toLinearMap, LinearOrientation.map_symm_map]

variable {Js : X → Submodule ℝ F} {J : Submodule ℝ F}

theorem fmap (ho : SubspaceLimit l Ks os K o)
    {Ts : ∀ x, Ks x →ₗ[ℝ] Js x} {T : K →ₗ[ℝ] J}
    (hs : ∀ᶠ x in l, Bijective (Ts x)) (h : Bijective T)
    (lim : ∀ (vs : ∀ x, Ks x) (v : K),
      Tendsto (fun x => (vs x : E)) l (𝓝 (v : E)) →
      Tendsto (fun x => (Ts x (vs x) : F)) l (𝓝 (T v : F))) :
    SubspaceLimit l Js (fun x => LinearOrientation.fmap (Ts x) (os x)) J (LinearOrientation.fmap T o) := by
  obtain ⟨c, hc⟩ := ho
  have := c.finite_dimensional
  apply (of_frame (fs := fun x => (Ts x).comp (c.map x))
    ((hs.and c.bijective).mono fun _ hx => hx.1.comp hx.2) h (fun v => lim _ _ (c.converges v)) o).congr
  filter_upwards [hs, c.bijective, hc] with x hs hb he
  rw [LinearOrientation.fmap_comp_apply hs hb, he]

theorem fmap_prod
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Us : X → Submodule ℝ G} {U : Submodule ℝ G} {as' : ∀ x, LinearOrientation (Us x)} {a : LinearOrientation U}
    (ho : SubspaceLimit l Ks os K o) (ha : SubspaceLimit l Us as' U a)
    {Ts : ∀ x, (Ks x × Us x) →ₗ[ℝ] Js x} {T : (K × U) →ₗ[ℝ] J}
    (hs : ∀ᶠ x in l, Bijective (Ts x)) (h : Bijective T)
    (lim : ∀ (vs : ∀ x, Ks x) (v : K) (ws : ∀ x, Us x) (w : U),
      Tendsto (fun x => (vs x : E)) l (𝓝 (v : E)) →
      Tendsto (fun x => (ws x : G)) l (𝓝 (w : G)) →
      Tendsto (fun x => (Ts x (vs x, ws x) : F)) l (𝓝 (T (v,w) : F))) :
    SubspaceLimit l Js (fun x => LinearOrientation.fmap (Ts x) (LinearOrientation.prod (os x) (as' x))) J
      (LinearOrientation.fmap T (LinearOrientation.prod o a)) := by
  obtain ⟨c, hc⟩ := ho
  obtain ⟨d, hd⟩ := ha
  have := c.finite_dimensional
  have := d.finite_dimensional
  have bij : ∀ᶠ x in l, Bijective ((c.map x).prodMap (d.map x)) :=
    (c.bijective.and d.bijective).mono fun _ hx => hx.1.prodMap hx.2
  apply (of_frame (fs := fun x => (Ts x).comp ((c.map x).prodMap (d.map x)))
    ((hs.and bij).mono fun _ hx => hx.1.comp hx.2) h
    (fun v => lim _ _ _ _ (c.converges v.1) (d.converges v.2)) _).congr
  filter_upwards [hs, bij, c.bijective, d.bijective, hc, hd] with x hs hb bc bd hc hd
  rw [LinearOrientation.fmap_comp_apply hs hb, LinearOrientation.fmap_prodMap bc bd, hc, hd]

theorem fmap_prod_right_const [FiniteDimensional ℝ V]
    (ho : SubspaceLimit l Ks os K o)
    {Ts : ∀ x, (Ks x × V) →ₗ[ℝ] Js x} {T : (K × V) →ₗ[ℝ] J}
    (hs : ∀ᶠ x in l, Bijective (Ts x)) (h : Bijective T)
    (lim : ∀ (vs : ∀ x, Ks x) (v : K) (w : V),
      Tendsto (fun x => (vs x : E)) l (𝓝 (v : E)) →
      Tendsto (fun x => (Ts x (vs x, w) : F)) l (𝓝 (T (v,w) : F)))
    (a : LinearOrientation V) :
    SubspaceLimit l Js (fun x => LinearOrientation.fmap (Ts x) (LinearOrientation.prod (os x) a)) J
      (LinearOrientation.fmap T (LinearOrientation.prod o a)) := by
  obtain ⟨c, hc⟩ := ho
  have := c.finite_dimensional
  have bi : Bijective (LinearMap.id : V →ₗ[ℝ] V) := bijective_id
  have bij : ∀ᶠ x in l, Bijective ((c.map x).prodMap (LinearMap.id : V →ₗ[ℝ] V)) :=
    c.bijective.mono fun _ hx => hx.prodMap bi
  apply (of_frame (fs := fun x => (Ts x).comp ((c.map x).prodMap LinearMap.id))
    ((hs.and bij).mono fun _ hx => hx.1.comp hx.2) h
    (fun v => lim _ _ _ (c.converges v.1)) _).congr
  filter_upwards [hs, bij, c.bijective, hc] with x hs hb bc hc
  rw [LinearOrientation.fmap_comp_apply hs hb, LinearOrientation.fmap_prodMap bc bi, hc, LinearOrientation.fmap_id, SignEquiv.refl_apply]

end SubspaceLimit

end Yamabe.Fredholm

end

end OAI
