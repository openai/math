module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.CechCocycles
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MonodromyGeometry
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering
import Mathlib.Topology.Homotopy.Lifting

/-!
# Aligning Čech cocycles with deck representations — proof

Some points of comparison:
* As in the prior HodgeBounds formalization, construct a frame cover.
  We do this directly using `FiberBundleCore` (no common
  smallness constraint on group, atlas, base).
* Includes short modified adaptation of
  `OAI/Geometry/HyperbolicGroups/FinitePolyhedronVoltage.lean`
  (OpenAI November release, Apache-2.0, see LICENSE)
  `Voltage.core` etc.: corresponding `FiberBundleCore` construction,
  there in the special case of constant (voltage) transitions.
* Use Sea's tautological frame for the converse.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Cech

open Set Filter Topology SurfaceMetric
open scoped unitInterval

universe u v

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
variable {q : T → S} {α : Type u} {U : α → Set S}

section Frame

variable {G : Type v} [Group G] {θ : α → α → S → G}

/-- Lift into the frame cover. -/
lemma parallel [LocallyPathConnectedSpace T] [SimplyConnectedSpace T]
    (ct : Continuous q) (h : Cocycle U θ)
    {i₀ x₀} (hx : q x₀ ∈ U i₀) :
    ∃ b, Parallel U θ q b ∧ b i₀ x₀ = 1 := by
  let : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  choose k hk using h.cov
  let Z : FiberBundleCore α S G := {
    baseSet := U
    isOpen_baseSet := h.op
    indexAt := k
    mem_baseSet_at := hk
    coordChange i j x g := θ i j x * g
    coordChange_self _ _ hx _ := by rw [h.self hx, one_mul]
    coordChange_comp _ _ _ _ hx _ := by
      rw [← mul_assoc, h.trans hx.1.1 hx.1.2 hx.2]
    continuousOn_coordChange i j p hp := by
      have : ContinuousAt (θ i j) p.1 :=
        continuousAt_const.congr ((h.lc hp.1.1 hp.1.2).mono fun _ hz => hz.symm)
      exact ((this.comp continuousAt_fst).mul continuousAt_snd).continuousWithinAt
  }
  have cov : IsCoveringMap Z.proj := FiberBundle.isCoveringMap
  let e := (Z.localTriv i₀).toOpenPartialHomeomorph
  obtain ⟨F,h₀,hF⟩ := (cov.existsUnique_continuousMap_lifts ⟨q,ct⟩ x₀
    (e.symm (q x₀,1)) rfl).exists
  have eq (x) : Z.proj (F x) = q x := congrFun hF x
  refine ⟨fun i x => ((Z.localTriv i) (F x)).2, ⟨?_, ?_⟩, ?_⟩
  · intro i x hi
    rw [← eq] at hi
    exact (((Z.localTriv i).toOpenPartialHomeomorph.continuousAt hi).comp
      F.continuous.continuousAt).snd ((isOpen_discrete {_}).mem_nhds rfl)
  · intro i j x hi hj
    rw [← eq] at hi hj ⊢
    exact Z.coordChange_comp _ _ _ _ ⟨⟨hk _,hi⟩,hj⟩ (F x).2
  · change (e (F x₀)).2 = 1
    rw [h₀, e.right_inv]
    exact ⟨hx, mem_univ _⟩

/-- Propagate a locally constant, chart-independent predicate. -/
public lemma Cover.propagate [PreconnectedSpace T] (h : Cover U)
    (ct : Continuous q) (P : α → T → Prop)
    (change : ∀ ⦃i j x⦄, q x ∈ U i → q x ∈ U j → P i x → P j x)
    (lc : ∀ ⦃i x⦄, q x ∈ U i → ∀ᶠ y in 𝓝 x, (P i y ↔ P i x))
    {i₀ x₀} (hx : q x₀ ∈ U i₀) (p : P i₀ x₀) :
    ∀ ⦃i x⦄, q x ∈ U i → P i x := by
  choose k hk using fun x => h.cov (q x)
  have l : IsLocallyConstant (fun x => P (k x) x) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [lc (hk x), ct.continuousAt.eventually ((h.op _).eventually_mem (hk x))]
      with y e hy
    exact propext ((Iff.intro (change (hk y) hy) (change hy (hk y))).trans e)
  intro _ x hi
  exact change (hk x) hi ((l.apply_eq_of_preconnectedSpace x₀ x).mp (change hx (hk _) p))

variable {b : α → T → G}

lemma Parallel.agree [PreconnectedSpace T] (a : Parallel U θ q b)
    {c} (d : Parallel U θ q c) (h : Cocycle U θ) (ct : Continuous q)
    {i₀ x₀} (hx : q x₀ ∈ U i₀) (hb : b i₀ x₀ = c i₀ x₀) :
    ∀ ⦃i x⦄, q x ∈ U i → b i x = c i x := by
  refine h.propagate ct (fun i x => b i x = c i x) ?_ ?_ hx hb
  · intro i j x hi hj e
    rw [← a.change hi hj, ← d.change hi hj, e]
  · intro i x hi
    filter_upwards [a.lc hi, d.lc hi] with y eb ec
    rw [eb,ec]

omit [TopologicalSpace S] in
lemma Parallel.move (a : Parallel U θ q b) {T' : Type} [TopologicalSpace T']
    {r : T' → S} {f : T' → T} (ct : Continuous f) (e : ∀ t, q (f t) = r t)
    (g : G) : Parallel U θ r (fun i t => b i (f t) * g) where
  lc i t ht :=
    (ct.continuousAt.eventually (a.lc (x := f t) (by rw [e]; exact ht))).mono
      (fun _ h => congrArg (· * g) h)
  change i j t hi hj := by
    rw [← e] at hi hj ⊢
    rw [← mul_assoc, a.change hi hj]

variable {i₀ : α} {x₀ : T}

lemma align [LocallyPathConnectedSpace T] [SimplyConnectedSpace T]
    (h : Cocycle U θ) (ct : Continuous q) (hx : q x₀ ∈ U i₀) :
    ∃ ρ b, Aligned U θ q ρ b ∧ b i₀ x₀ = 1 := by
  obtain ⟨b,a,hb⟩ := parallel ct h hx
  let r (γ : deck q) := (b i₀ (γ.val x₀))⁻¹
  have c (γ : deck q) : ∀ ⦃i x⦄, q x ∈ U i → b i (γ.val x) * r γ = b i x :=
    (a.move γ.val.continuous (deck_act γ) (r γ)).agree a h ct hx
      ((mul_inv_cancel _).trans hb.symm)
  have mul (γ δ) : r (γ * δ) = r γ * r δ := by
    refine mul_left_cancel ((c _ hx).trans ?_)
    change _ = b i₀ (γ.val (δ.val x₀)) * _
    rw [← mul_assoc, c _ (by rwa [deck_act (p := q)]), c _ hx]
  exact ⟨MonoidHom.mk' r mul, b, ⟨a,c⟩, hb⟩

variable {ρ : deck q →* G}

omit [TopologicalSpace S] in
lemma Aligned.turn (a : Aligned U θ q ρ b) (hx : q x₀ ∈ U i₀) (hb : b i₀ x₀ = 1)
    (γ : deck q) :
    b i₀ (γ.val x₀) = (ρ γ)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((a.compat γ hx).trans hb)

lemma Aligned.preserve [PreconnectedSpace T] (a : Aligned U θ q ρ b)
    (h : Cocycle U θ) (ct : Continuous q)
    (hx : q x₀ ∈ U i₀) (hb : b i₀ x₀ = 1) (P : G → Prop)
    (one : P 1)
    (change : ∀ i j x, x ∈ U i → x ∈ U j → ∀ g, P g → P (θ i j x * g)) :
    (∀ i x, q x ∈ U i → P (b i x) ∧ P ((b i x)⁻¹)) ∧ ∀ γ, P (ρ γ) := by
  have step {i j x g} (hi : q x ∈ U i) (hj : q x ∈ U j)
      (p : P (b i x * g)) : P (b j x * g) := by
    rw [← a.change hi hj, mul_assoc]
    exact change _ _ _ hi hj _ p
  have all : ∀ ⦃i x⦄, q x ∈ U i → ∀ g, P g ↔ P (b i x * g) := by
    refine h.propagate ct (fun i x => ∀ g, P g ↔ P (b i x * g)) ?_ ?_ hx
      (fun g => by rw [hb,one_mul])
    · exact fun _ _ _ hi hj hi' g => (hi' g).trans ⟨step hi hj, step hj hi⟩
    · intro _ _ hi
      filter_upwards [a.lc hi] with _ e
      rw [e]
  constructor
  · intro i x hi
    exact ⟨mul_one (b i x) ▸ (all hi _).mp one, (all hi _).mpr (by rwa [mul_inv_cancel])⟩
  · intro γ
    exact (all (i := i₀) (x := γ.val x₀) (by rwa [deck_act (p := q)]) _).mpr
      (by rwa [a.compat γ hx, hb])

lemma based [LocallyPathConnectedSpace T]
    (hq : Reg q) (h : Cocycle U θ) (hx : q x₀ ∈ U i₀)
    (a : Aligned U θ q ρ b) (hb : b i₀ x₀ = 1) :
    BasedFacts U θ q ρ b i₀ x₀ := by
  have := hq.connected
  have : PathConnectedSpace T := .of_locallyPathConnectedSpace
  have ct := hq.cover.continuous
  have lift (p : Path (q x₀) (q x₀)) :
      ∃ (γ : deck q) (ℓ : Path x₀ (γ.val x₀)), ∀ t, q (ℓ t) = p t := by
    obtain ⟨ℓ,e,s⟩ := hq.cover.exists_path_lifts p x₀ p.source
    obtain ⟨γ,k⟩ := hq.transitive (x := x₀) ((congrFun e 1).trans p.target).symm
    exact ⟨γ, ⟨ℓ,s,k.symm⟩, congrFun e⟩
  have ends (γ : deck q) (p : Path (q x₀) (q x₀)) (ℓ : Path x₀ (γ.val x₀))
      (e : ∀ t, q (ℓ t) = p t) :
      ∃ v, Parallel U θ p v ∧ v i₀ 0 = 1 ∧ v i₀ 1 = (ρ γ)⁻¹ := by
    refine ⟨_, a.move ℓ.continuous e 1, ?_, ?_⟩
    · rw [mul_one, ℓ.source, hb]
    · rw [mul_one, ℓ.target, a.turn hx hb]
  have turn (γ : deck q) (p : Path (q x₀) (q x₀)) (ℓ : Path x₀ (γ.val x₀))
      (e : ∀ t, q (ℓ t) = p t) (w) (d : Parallel U θ p w) (s : w i₀ 0 = 1) :
      w i₀ 1 = (ρ γ)⁻¹ := by
    obtain ⟨v,hv,v₀,v₁⟩ := ends γ p ℓ e
    exact (d.agree hv h p.continuous (by rwa [p.source]) (s.trans v₀.symm)
      (by rwa [p.target])).trans v₁
  refine ⟨?_, a.preserve h ct hx hb, ?_, turn, ?_⟩
  · intro _ c d hc
    have eq := d.agree a.toParallel h ct hx (hc.trans hb.symm)
    refine ⟨?_, @eq⟩
    ext γ
    apply inv_injective
    rw [← d.turn hx hc, ← a.turn hx hb]
    exact eq (by rwa [deck_act (p := q)])
  · intro p
    obtain ⟨γ,ℓ,e⟩ := lift p
    obtain ⟨v,hv,v₀,-⟩ := ends γ p ℓ e
    exact ⟨v,hv,v₀, fun _ d s _ _ hm =>
      d.agree hv h p.continuous (by rwa [p.source]) (s.trans v₀.symm) hm⟩
  · intro g
    constructor
    · rintro ⟨γ,rfl⟩
      let ℓ := PathConnectedSpace.somePath x₀ ((γ⁻¹).val x₀)
      let p : Path (q x₀) (q x₀) :=
        (ℓ.map ct).cast rfl (deck_act γ⁻¹ x₀).symm
      exact ⟨p, by simpa only [map_inv, inv_inv] using ends γ⁻¹ p ℓ (fun _ => rfl)⟩
    · rintro ⟨p,v,hv,v₀,rfl⟩
      obtain ⟨γ,ℓ,e⟩ := lift p
      exact ⟨γ⁻¹, (map_inv _ γ).trans (turn γ p ℓ e v hv v₀).symm⟩

end Frame

lemma sheets (hq : Reg q) :
    ∃ U : T → Set S, ∃ s, Sheets U q s ∧ ∀ i, q i ∈ U i ∧ s i (q i) = i := by
  choose e he eq using hq.cover.isLocalHomeomorph
  have hit i : q i ∈ (e i).target := eq i ▸ (e i).map_source (he i)
  refine ⟨_, _, ⟨⟨fun i => (e i).open_target, ?_⟩, fun i => (e i).symm.continuousOn, ?_⟩,
    fun i => ⟨hit i, (eq i).symm ▸ (e i).left_inv (he i)⟩⟩
  · intro x
    obtain ⟨i,rfl⟩ := hq.surj x
    exact ⟨i, hit i⟩
  · intro i x hx
    rw [eq i]
    exact (e i).right_inv hx

variable {X : Type v} [MetricSpace X]

lemma fields {θ : α → α → S → X ≃ᵢ X} (hq : Reg q) (h : Cocycle U θ)
    {ρ b} (a : Aligned U θ q ρ b) :
    FieldFacts U θ q ρ b where
  of_sees := by
    intro f g see
    constructor
    · intro γ x
      obtain ⟨i,hi⟩ := h.cov (q x)
      apply (b i (γ.val x)).injective
      rw [← IsometryEquiv.mul_apply, a.compat γ hi, see hi, see, deck_act γ]
      rwa [deck_act γ]
    · intro i j y hi hj
      obtain ⟨x,rfl⟩ := hq.surj y
      rw [← see hi, ← see hj, ← IsometryEquiv.mul_apply, a.change hi hj]
  lift := by
    intro g hg
    choose k hk using fun x => h.cov (q x)
    refine ⟨fun x => (b (k x) x).symm (g (k x) (q x)), ?_⟩
    intro i x hi
    rw [← a.change (hk x) hi, IsometryEquiv.mul_apply, IsometryEquiv.apply_symm_apply]
    exact hg (hk x) hi
  descend := by
    intro f hf
    choose s hs using hq.surj
    refine ⟨fun i y => b i (s y) (f (s y)), ?_⟩
    intro i x hi
    obtain ⟨γ,e⟩ := hq.transitive (hs (q x)).symm
    dsimp only
    rw [← e, hf γ, ← IsometryEquiv.mul_apply, a.compat γ hi]
  unique := by
    intro f g f' g' see see'
    constructor
    · rintro rfl i y hy
      obtain ⟨x,rfl⟩ := hq.surj y
      exact (see hy).symm.trans (see' hy)
    · intro eq
      funext x
      obtain ⟨i,hi⟩ := h.cov (q x)
      exact (b i x).injective ((see hi).trans ((eq i hi).trans (see' hi).symm))

lemma present (hq : Reg q) {s} (hs : Sheets U q s)
    (ρ : deck q →* (X ≃ᵢ X)) :
    ∃ θ b, Cocycle U θ ∧ Aligned U θ q ρ b ∧
      (∀ i x, q x ∈ U i → ∀ γ : deck q, γ.val x = s i (q x) → b i x = ρ γ) ∧
      (∀ i j x, x ∈ U i → x ∈ U j →
        ∀ γ : deck q, γ.val (s i x) = s j x → θ i j x = ρ γ) := by
  obtain ⟨r⟩ := EquivariantGeometry.taut hq ρ
  have val (γ : deck q) (x) : r.g (γ.val x) x = ρ γ := r.value γ x
  have comp {x y z w} (hx : q x = w) (hy : q y = w) (hz : q z = w) :
      r.g z y * r.g y x = r.g z x := by
    obtain ⟨γ,rfl⟩ := hq.transitive (hx.trans hy.symm)
    rw [val, r.compat γ _ _ (hz.trans hx.symm)]
  have ct {i x} (hi : x ∈ U i) : ContinuousAt (s i) x :=
    (hs.continuous i).continuousAt ((hs.op i).mem_nhds hi)
  refine ⟨fun i j x => r.g (s j x) (s i x), fun i x => r.g (s i (q x)) x,
    ⟨hs.toCover, ?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun _ _ _ => (val 1 _).trans (map_one _)
  · exact fun _ _ _ _ hi hj hk => comp (hs.proj hi) (hs.proj hj) (hs.proj hk)
  · intro i j x hi hj
    filter_upwards [(hs.op i).eventually_mem hi, (hs.op j).eventually_mem hj,
      ((ct hj).prodMk_nhds (ct hi)).eventually
        (r.const _ _ ((hs.proj hj).trans (hs.proj hi).symm))]
      with y hy hy' e
    exact e ((hs.proj hy').trans (hs.proj hy).symm)
  · intro i x hi
    have ht : ContinuousAt q x := hq.cover.continuous.continuousAt
    filter_upwards [ht.eventually ((hs.op i).eventually_mem hi),
      (((ct hi).comp ht).prodMk_nhds tendsto_id).eventually (r.const _ _ (hs.proj hi))]
      with y hy e
    exact e (hs.proj hy)
  · exact fun _ _ _ hi hj => comp rfl (hs.proj hi) (hs.proj hj)
  · intro γ i x hi
    rw [deck_act γ]
    exact r.compat _ _ _ (hs.proj hi)
  · exact fun _ _ _ γ e => by dsimp only; rw [← e, val]
  · exact fun _ _ _ _ _ γ e => by dsimp only; rw [← e, val]

public theorem dictionary : Dictionary.{u,v} := by
  intro S T _ _ _ q hq
  have := Curves.Covering.locallyPath hq.cover
  exact {
    align h := align h hq.cover.continuous
    based h _ _ hx := based hq h hx
    fields h := fields hq h
    sheets := sheets hq
    present hs := present hq hs
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Cech
