module
public import OAI.Yamabe.Winding.Covering
public import Mathlib.Topology.Covering.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

namespace OAI

public section
namespace Yamabe.Winding

open scoped unitInterval

variable {G H X : Type*} [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X]

/-- Hypotheses for covering-space winding lemmas, with the projection bundled as a hom. -/
structure CoveringHom (p : G →* H) : Prop where
  surjective : Function.Surjective p
  covering : IsCoveringMap p

namespace CoveringHom

variable {p : G →* H} (hp : CoveringHom p)

include hp

lemma unique [PreconnectedSpace X] {f g : X → G} (cf : Continuous f) (cg : Continuous g)
    (e : ∀ x, p (f x) = p (g x)) (x) (h : f x = g x) : f = g :=
  hp.covering.eq_of_comp_eq cf cg (funext e) x h

lemma lift_ok [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → H} (cf : Continuous f) {x : X} {b : G} (h : p b = f x) :
    Continuous (lift p f x b) ∧ lift p f x b x = b ∧ ∀ y, p (lift p f x b y) = f y := by
  obtain ⟨g, ⟨e, eq⟩, _⟩ := hp.covering.existsUnique_continuousMap_lifts ⟨f, cf⟩ x b h
  exact lift_spec ⟨g, g.continuous, e, fun _ => congrFun eq _⟩

lemma exists_lift [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : X → H} (cf : Continuous f) :
    ∃ g : X → G, Continuous g ∧ ∀ x, p (g x) = f x := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨b,h⟩ := hp.surjective (f x)
  have u := hp.lift_ok cf h
  exact ⟨_, u.1, u.2.2⟩

lemma path_lift {f : I → H} (cf : Continuous f) :
    ∃ g : I → G, Continuous g ∧ ∀ t, p (g t) = f t := by
  obtain ⟨b,h⟩ := hp.surjective (f 0)
  obtain ⟨g, hg, _⟩ := hp.covering.exists_path_lifts ⟨f, cf⟩ b h.symm
  exact ⟨g, g.continuous, congrFun hg⟩

lemma homotopy_lift {f : I × X → H} (cf : Continuous f)
    {g : X → G} (cg : Continuous g) (h : ∀ x, p (g x) = f (0,x)) :
    ∃ k : I × X → G, Continuous k ∧ (∀ x, k (0,x) = g x) ∧ ∀ z, p (k z) = f z :=
  ⟨_, (hp.covering.liftHomotopy ⟨f, cf⟩ ⟨g, cg⟩ (fun x => (h x).symm)).continuous,
    fun _ => hp.covering.liftHomotopy_zero .., congrFun (hp.covering.liftHomotopy_lifts ..)⟩

lemma fiber_discrete (b : H) : DiscreteTopology (p ⁻¹' {b}) := (hp.covering b).1

lemma wind_of_normalized {γ : I → H} {g : I → G} (cg : Continuous g) (h : g 0 = 1)
    (eq : ∀ t, p (g t) = (γ 0)⁻¹ * γ t) : liftedEndpoint p γ = g 1 := by
  obtain ⟨c, u, v⟩ := lift_spec (p := p) (f := fun t => (γ 0)⁻¹ * γ t) ⟨g,cg,h,eq⟩
  exact congrFun (hp.unique c cg (fun t => (v t).trans (eq t).symm) 0 (u.trans h.symm)) _

variable [IsTopologicalGroup G]

lemma wind_of_lift {γ : I → H} {g : I → G} (cg : Continuous g)
    (eq : ∀ t, p (g t) = γ t) : liftedEndpoint p γ = (g 0)⁻¹ * g 1 :=
  hp.wind_of_normalized (g := fun t => (g 0)⁻¹ * g t) (continuous_const.mul cg)
    (inv_mul_cancel _) (by simp [eq])

omit [IsTopologicalGroup G] in
lemma wind_const (b : H) : liftedEndpoint p (fun _ => b) = 1 :=
  hp.wind_of_normalized (g := fun _ => 1) continuous_const rfl (by simp)

lemma proj_wind {γ : I → H} (c : Continuous γ) :
    p (liftedEndpoint p γ) = (γ 0)⁻¹ * γ 1 := by
  obtain ⟨g, cg, hg⟩ := hp.path_lift c
  rw [hp.wind_of_lift cg hg, map_mul, map_inv, hg, hg]

lemma proj_wind_loop {γ : I → H} (c : Continuous γ) (e : γ 0 = γ 1) :
    p (liftedEndpoint p γ) = 1 := by rw [hp.proj_wind c, e, inv_mul_cancel]

lemma ker_central [PreconnectedSpace G] {a : G} (ha : p a = 1) (b : G) :
    Commute a b :=
  congrFun (hp.unique (f := fun t => a * t) (g := fun t => t * a)
    (continuous_const.mul continuous_id') (continuous_id'.mul continuous_const)
    (by simp [ha]) 1 (by simp)) b

lemma wind_mul [PreconnectedSpace G] {γ η : I → H} (c : Continuous γ) (d : Continuous η)
    (e : γ 0 = γ 1) : liftedEndpoint p (fun t => γ t * η t) = liftedEndpoint p γ * liftedEndpoint p η := by
  obtain ⟨g, cg, hg⟩ := hp.path_lift c
  obtain ⟨f, cf, hf⟩ := hp.path_lift d
  have eq : ∀ t, p (g t * f t) = γ t * η t := by simp [hg, hf]
  have he := hp.ker_central (hp.proj_wind_loop c e) (f 0)⁻¹
  have cgf : Continuous (fun t => g t * f t) := cg.mul cf
  rw [hp.wind_of_lift cgf eq, hp.wind_of_lift cf hf,
      ← mul_assoc (liftedEndpoint p γ), he.eq, hp.wind_of_lift cg hg]
  simp [mul_assoc]

variable [IsTopologicalGroup H]

lemma wind_inv [PreconnectedSpace G] {γ : I → H} (c : Continuous γ) (e : γ 0 = γ 1) :
    liftedEndpoint p (fun t => (γ t)⁻¹) = (liftedEndpoint p γ)⁻¹ := by
  apply mul_left_cancel (a := liftedEndpoint p γ)
  have d : Continuous (fun t => (γ t)⁻¹) := c.inv
  rw [mul_inv_cancel, ← hp.wind_mul c d e]
  simp [hp.wind_const]

omit [IsTopologicalGroup G] in
lemma continuous_wind {γ : X → I → H} (c : Continuous (fun z : X × I => γ z.1 z.2)) :
    Continuous (fun x => liftedEndpoint p (γ x)) := by
  have d : Continuous (fun z : I × X => (γ z.2 0)⁻¹ * γ z.2 z.1) :=
    (c.comp (continuous_snd.prodMk continuous_const)).inv.mul
      (c.comp (continuous_snd.prodMk continuous_fst))
  obtain ⟨k, ck, hk, eq⟩ := hp.homotopy_lift d (g := fun _ => 1) continuous_const (by simp)
  have e (x) : liftedEndpoint p (γ x) = k (1,x) :=
    hp.wind_of_normalized (g := fun t => k (t,x))
      (ck.comp (continuous_id.prodMk continuous_const)) (hk _) (fun t => eq _)
  simp_rw [e]
  exact ck.comp (continuous_const.prodMk continuous_id)

open scoped Topology

lemma eventually_wind {γ : X → I → H} (c : Continuous (fun z : X × I => γ z.1 z.2))
    (e : ∀ x, γ x 0 = γ x 1) (x) :
    ∀ᶠ y in 𝓝 x, liftedEndpoint p (γ y) = liftedEndpoint p (γ x) := by
  let f (x) : p ⁻¹' {1} :=
    ⟨liftedEndpoint p (γ x), hp.proj_wind_loop (c.comp (continuous_const.prodMk continuous_id)) (e x)⟩
  have cf : Continuous f := (hp.continuous_wind c).subtype_mk _
  have := hp.fiber_discrete 1
  have h : ∀ᶠ y in 𝓝 x, f y = f x := cf.continuousAt (x := x) (U := {f x}) (by simp)
  exact h.mono fun _ hy => congrArg Subtype.val hy

lemma const_wind [PreconnectedSpace X] {γ : X → I → H}
    (c : Continuous (fun z : X × I => γ z.1 z.2))
    (e : ∀ x, γ x 0 = γ x 1) (x y) :
    liftedEndpoint p (γ x) = liftedEndpoint p (γ y) := by
  have eq (x) : p (liftedEndpoint p (γ x)) = 1 :=
    hp.proj_wind_loop (c.comp (continuous_const.prodMk continuous_id)) (e x)
  exact congrFun (hp.unique (hp.continuous_wind c) (g := fun _ => liftedEndpoint p (γ y)) continuous_const
    (fun z => (eq z).trans (eq y).symm) y rfl) x

open Filter

omit hp in
lemma of_local_inverse (c : Continuous p) (hs : Function.Surjective p)
    {g : H → G} (cg : ContinuousAt g 1)
    (gl : ∀ᶠ x in 𝓝 1, g (p x) = x) (gr : ∀ᶠ y in 𝓝 1, p (g y) = y) :
    CoveringHom p := by
  have g1 := gl.self_of_nhds
  rw [map_one] at g1
  have op : IsOpenMap p := by
    rw [IsTopologicalGroup.isOpenMap_iff_nhds_one]
    intro s hv
    have t : Tendsto g (𝓝 1) (𝓝 1) := g1 ▸ cg
    have e : ∀ᶠ y in 𝓝 1, p (g y) ∈ s := t (U := p ⁻¹' s) hv
    exact (e.and gr).mono (by rintro y ⟨h,k⟩; rwa [← k])
  refine ⟨hs, ((op.isQuotientMap c hs).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    ?_).isCoveringMap⟩
  rw [isDiscrete_iff_discreteTopology]
  change DiscreteTopology p.ker
  apply discreteTopology_of_isOpen_singleton_one
  rw [isOpen_iff_mem_nhds]
  rintro _ rfl
  have t : Tendsto (fun x : p.ker => (x : G)) (𝓝 1) (𝓝 1) := continuous_subtype_val.continuousAt
  refine (t.eventually gl).mono (fun x hx => ?_)
  have hx' : p x = 1 := x.2
  rw [hx', g1] at hx
  exact Subtype.ext hx.symm

omit hp in
lemma of_local_homeomorph (h : IsLocalHomeomorph p) (hs : Function.Surjective p) :
    CoveringHom p := by
  obtain ⟨e,u,eq⟩ := h 1
  have v := e.map_source u
  rw [← eq, map_one] at v
  refine of_local_inverse h.continuous hs (e.continuousAt_symm v) ?_ ?_
  · filter_upwards [e.open_source.mem_nhds u] with x hx
    rw [eq]; exact e.left_inv hx
  · filter_upwards [e.open_target.mem_nhds v] with x hx
    rw [eq]; exact e.right_inv hx

omit [IsTopologicalGroup G] in
lemma comp {F : Type*} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    {q : F →* G} (hq : CoveringHom q) : CoveringHom (p.comp q) :=
  of_local_homeomorph (hp.covering.isLocalHomeomorph.comp hq.covering.isLocalHomeomorph)
    (hp.surjective.comp hq.surjective)

end CoveringHom
end Yamabe.Winding

end

end OAI
