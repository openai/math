module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompactifiedLift
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCap

/-!
# Geometry for finite monodromy via roofs

For *Arithmetic estimates* §C and *p-adic Schanuel* §9. In support of `Cargo` (independence of field
cost etc.) and `Ticket` (fees and equivariance of solutions).
Also assembles `CompactifiedLifts`: precise disk lifting criterion on compactifications.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter Function
open scoped Topology

universe u

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U]
  {p : U → S}
  {X : Type u} [MetricSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}

section Relay

variable {I K : Type} {P : I → Port S} {c : Cap S}
  {R : I → Port c.X}
  {b : T → S} {a : Cap T} {z : a.X → c.X}
  {Q : K → Port a.X} {σ : K → I}

namespace Inlet

lemma center (h : Inlet c P R) (i) : (R i).center = c.ι (P i).center :=
  h.disk i _ (mem_closedBall_self (Real.exp_pos _).le)

lemma radius (h : Inlet c P R) (i) : (R i).radius = (P i).radius :=
  congrArg Real.exp (h.level i)

lemma exists_inlet (hp : Legal P) (c : Cap S) : ∃ R, Inlet c P R := by
  let R (i : I) : Port c.X :=
    ⟨Tile.ofInjOn (c.ι ∘ (P i).tile) _ (P i).tile.open_source
      (fun _ hx _ hy h => (P i).tile.injOn hx hy (c.embed.injective h))
      (fun z hz => (c.hol _).comp _ ((P i).tile.hol hz)), (P i).level⟩
  refine ⟨R, ⟨hp.sound, ?_⟩, fun _ => rfl, fun _ _ _ => rfl⟩
  intros i j ne
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  exact disjoint_left.mp (hp.disjoint ne) ⟨x, hx, rfl⟩ ⟨y, hy, c.embed.injective e⟩

lemma relay (hz : Prolong a c b z) (h : Inlet c P R) :
    Relay a b P Q σ ↔ DiskLifts z R Q σ := by
  have lift y s (e : z y = c.ι s) : ∃ t, y = a.ι t ∧ b t = s := by
    obtain ⟨t, ht, rfl⟩ := (hz.fiber s).subset e
    exact ⟨t, rfl, ht⟩
  constructor
  · intro r
    refine ⟨r.legal, fun j => (r.level j).trans (h.level _).symm, ?_, ?_⟩
    · intro j x hx
      obtain ⟨t, e, et⟩ := r.disk j x hx
      have eq : (Q j).radius = (P (σ j)).radius := congrArg Real.exp (r.level j)
      rw [h.disk _ x (eq ▸ hx), e, hz.comm, et]
    · intro i y e
      obtain ⟨t, rfl, et⟩ := lift _ _ (e.trans (h.center i))
      exact r.complete i t et
  · intro w
    have le j := (w.level j).trans (h.level _)
    refine ⟨w.legal, le, ?_, ?_⟩
    · intro j x hx
      have eq : (Q j).radius = (P (σ j)).radius := congrArg Real.exp (le j)
      exact lift _ _ ((w.disk j x hx).trans (h.disk _ x (eq ▸ hx)))
    · intro i t et
      exact w.complete i _ (by rw [hz.comm, et, h.center])

lemma cover (hb : FiniteHol b) (hz : Prolong a c b z) (h : Inlet c P R)
    (hd : ∀ i, Disjoint (P i).disk (branchValues b)) (i) :
    IsCoveringMapOn z (R i).disk := by
  apply (hz.finiteHol hb).cover.mono
  rintro _ ⟨x, hx, rfl⟩
  rw [h.radius i] at hx
  rw [h.disk i x hx]
  exact hz.regular (disjoint_left.mp (hd i) ⟨x, hx, rfl⟩)

end Inlet

lemma Relay.loaded [Nonempty I] [ConnectedSpace S] [IsSurface S] [IsSurface T]
    (h : Relay a b P Q σ) (hb : FiniteHol b) : Loaded Q := by
  intro x
  have := ChartedSpace.locallyPathConnectedSpace ℂ a.X
  let E := a.ι ⁻¹' connectedComponent x
  have cl : IsClopen E := isClopen_connectedComponent.preimage a.embed.continuous
  have ne : E.Nonempty := a.dense.exists_mem_open isOpen_connectedComponent
    ⟨_, mem_connectedComponent⟩
  have bi : IsClopen (b '' E) :=
    ⟨hb.proper.isClosedMap _ cl.isClosed, hb.isOpenMap _ cl.isOpen⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨t, ht, e⟩ := (bi.eq_univ (ne.image _)).symm.subset (mem_univ (P i).center)
  obtain ⟨j, -, eq⟩ := h.complete i t e
  exact ⟨j, eq.symm ▸ (ht : a.ι t ∈ connectedComponent x)⟩

end Relay

theorem CompactifiedLifts.of_prerequisites : CompactifiedLifts where
  inlet := Inlet.exists_inlet
  relay := Inlet.relay
  cover := Inlet.cover
  loaded hb h := h.loaded hb

/-! ## Frames

For a Roof whose subgroup is killed by ρ, there are natural frames:
at y over x, take the ρ-value of any γ with q γ x = y.
Same construction on the original regular cover itself.
-/

namespace EquivariantGeometry

section

variable {U S Y : Type} [TopologicalSpace U] [TopologicalSpace S]
  [TopologicalSpace Y] {p : U → S} {ρ : deck p →* (X ≃ᵢ X)}
  {b : Y → S} {q : U → Y}

structure Frame (ρ : deck p →* (X ≃ᵢ X)) (b : Y → S) (q : U → Y) where
  g : Y → U → X ≃ᵢ X
  const : ∀ y x, b y = p x → ∀ᶠ z in 𝓝 (y, x), b z.1 = p z.2 → g z.1 z.2 = g y x
  compat : ∀ (γ : deck p) y x, b y = p x → g y (γ.val x) * ρ γ = g y x
  value : ∀ (γ : deck p) x, g (q (γ.val x)) x = ρ γ
  full : ∀ y x, b y = p x → ∃ γ : deck p, q (γ.val x) = y

lemma frame (hp : Reg p) (bs : IsLocallyInjective b) (surj : Surjective q)
    (ct : Continuous q) (comm : ∀ x, b (q x) = p x)
    (sep : ∀ (γ δ : deck p) x, q (γ.val x) = q (δ.val x) → ρ γ = ρ δ) :
    Nonempty (Frame ρ b q) := by
  classical
  let g y x := ρ (Classical.epsilon fun γ : deck p => q (γ.val x) = y)
  have val (γ : deck p) x : g (q (γ.val x)) x = ρ γ :=
    sep _ _ x (Classical.epsilon_spec (show ∃ δ : deck p, q (δ.val x) = q (γ.val x) from ⟨γ, rfl⟩))
  have full y x (e : b y = p x) : ∃ γ : deck p, q (γ.val x) = y := by
    obtain ⟨x', rfl⟩ := surj y
    obtain ⟨γ, h⟩ := hp.transitive (e.symm.trans (comm x'))
    exact ⟨γ, congrArg q h⟩
  refine ⟨⟨g, ?_, ?_, val, full⟩⟩
  · intro y x e
    obtain ⟨γ, rfl⟩ := full y x e
    obtain ⟨s, so, ys, inj⟩ := bs (q (γ.val x))
    filter_upwards [continuousAt_fst.eventually (so.eventually_mem ys),
      ((ct.comp γ.val.continuous).continuousAt.comp continuousAt_snd).eventually
        (so.eventually_mem ys)] with z hz gz ez
    change q (γ.val z.2) ∈ s at gz
    rw [inj hz gz (by rw [ez, comm, deck_act γ]), val, val]
  · intro γ y x e
    obtain ⟨δ, rfl⟩ := full y _ (e.trans (deck_act γ x).symm)
    rw [val, ← map_mul]
    exact (val (δ * γ) x).symm

lemma taut (hp : Reg p) (ρ : deck p →* (X ≃ᵢ X)) :
    Nonempty (Frame ρ p id) :=
  frame hp hp.cover.isLocalHomeomorph.isLocallyInjective surjective_id continuous_id
    (fun _ => rfl) fun _ _ _ h => congrArg _ (hp.deck_ext h)

end

section

lemma at_roof (hp : Reg p) (r : Roof p) (h : r.ψ.ker ≤ ρ.ker) :
    Nonempty (Frame ρ r.b r.q) :=
  frame hp r.b_reg.cover.isLocalHomeomorph.isLocallyInjective
    r.q_reg.surj r.q_hol.continuous r.comm (by
      intro γ δ x e
      rw [r.q_equiv, r.q_equiv] at e
      rw [← div_eq_one, ← map_div]
      apply h
      rw [MonoidHom.mem_ker, map_div, div_eq_one]
      exact r.b_reg.deck_ext e)

variable [WSpace X]

structure Berth (ρ : deck p →* (X ≃ᵢ X)) (r : Roof p) where
  f : Frame ρ r.b r.q
  w : ∀ γ, WMap (ρ γ)

lemma Berth.exists (hp : Reg p) (r : Roof p) (h : r.ψ.ker ≤ ρ.ker)
    (hw : ∀ γ, WMap (ρ γ)) : Nonempty (Berth ρ r) :=
  ⟨⟨(at_roof hp r h).some, hw⟩⟩

variable {r : Roof p}

def Berth.v (br : Berth ρ r) : GeometricSystem ρ where
  T := r.T
  b := r.b
  finite := ⟨r.b_hol, DeckQuotients.proper r.b_reg.cover r.b_finite, r.b_finite⟩
  cap := r.cap
  frame := br.f.g
  const := br.f.const
  compat := br.f.compat
  w := by
    intro y x e
    obtain ⟨γ, rfl⟩ := br.f.full y x e
    rw [br.f.value]
    exact br.w γ

lemma Berth.value (br : Berth ρ r) (x : U) :
    br.v.frame (r.q x) x = 1 :=
  (br.f.value 1 x).trans (map_one _)

end

/-! ## Pointed factorization

Every vessel factors through a kernel Roof (Roof for which the
kernel of ψ is exactly that of ρ). In fact the factor map can be chosen
through any prescribed pair of points (over the same base point).
Moreover, the frames will match up to a locally constant
function g on the vessel (including at the cap!).

Rather than going through covering theory or path lifting,
we read off this factorization from the frames directly. Given the
specified points over x, align the frames by the necessary gauge
there. On every component we can choose a fixed gauge through which to
align the frames throughout, because the set of possible ones is
locally constant. And then the alignment **determines** the corresponding
point of the kernel Roof, since it distinguishes branches at least up to
the kernel of ρ. All of this can be done before putting on the caps;
extending the gauge through the cap uses that the `lee` filters (the
approach to a puncture) have connected bases.
-/

lemma extend (a : Cap T) {Y : Type*} {f : T → Y} (hf : IsLocallyConstant f) :
    ∃ g : a.X → Y, IsLocallyConstant g ∧ (∀ t, g (a.ι t) = f t) ∧ range g ⊆ range f := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  have lc : IsLocallyConstant (a.di.extend f) := by
    rw [IsLocallyConstant.iff_continuous]
    apply a.di.continuous_extend
    intro x
    obtain ⟨s, hs, pc, -⟩ := a.lee_base x univ_mem
    obtain ⟨t, ht⟩ := Filter.nonempty_of_mem hs
    exact ⟨f t, tendsto_const_nhds.congr' ((eventually_mem_set.mpr hs).mono fun _ =>
      hf.apply_eq_of_isPreconnected pc ht)⟩
  have eq := a.di.extend_eq hf.continuous
  refine ⟨_, lc, eq, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨t, h⟩ := a.dense.exists_mem_open (lc {_}) ⟨x, rfl⟩
  exact ⟨t, (eq t).symm.trans h⟩

variable [WSpace X]

/-- Values of all frames at t. -/
def choices (v : GeometricSystem ρ) (t : v.T) :=
  v.frame t '' p ⁻¹' {v.b t}

lemma germ_lift {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {q : A → B}
    {t} {J : Type*} {l : Filter J} {g : J → B}
    (hq : IsLocalHomeomorph q) (hg : Tendsto g l (𝓝 (q t))) :
    ∃ k, Tendsto k l (𝓝 t) ∧ q ∘ k =ᶠ[l] g := by
  obtain ⟨e, ht, rfl⟩ := hq t
  exact ⟨e.symm ∘ g, (e.tendsto_symm ht).comp hg,
    hg.eventually (e.eventually_right_inverse (e.map_source ht))⟩

omit [ChartedSpace ℂ U] in
lemma choices_lc (hp : Reg p) (v : GeometricSystem ρ) : IsLocallyConstant (choices v) := by
  have eq t x (e : v.b t = p x) :
      choices v t = range (fun γ => v.frame t x / ρ γ) := by
    have eq γ : v.frame t (γ.val x) = v.frame t x / ρ γ :=
      eq_div_iff_mul_eq'.mpr (v.compat γ t x e)
    ext g
    constructor
    · rintro ⟨y, h, rfl⟩
      obtain ⟨γ, rfl⟩ := hp.transitive (Eq.symm (h.trans e))
      exact ⟨γ, (eq γ).symm⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨_, (deck_act γ x).trans e.symm, eq γ⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro t
  obtain ⟨x, hx⟩ := hp.surj (v.b t)
  obtain ⟨k, kt, hk⟩ := germ_lift hp.cover.isLocalHomeomorph (t := x)
    (by rw [hx]; exact v.finite.hol.continuous.tendsto t)
  filter_upwards [hk, (tendsto_id.prodMk_nhds kt).eventually (v.const t x hx.symm)] with y hy h
  change v.b y = p (k y) → v.frame y (k y) = _ at h
  rw [eq t x hx.symm, eq y _ hy.symm, h hy.symm]

omit [ChartedSpace ℂ U] in
/-- Consistently select gauges, through any specified one. -/
lemma prefer (hp : Reg p) (v : GeometricSystem ρ) {t x} (e : v.b t = p x) :
    ∃ g : v.cap.X → X ≃ᵢ X,
      IsLocallyConstant g ∧ (∀ s, g (v.cap.ι s) ∈ choices v s) ∧
      (∀ y, WMap (g y)) ∧ g (v.cap.ι t) = v.frame t x := by
  classical
  let pick (A : Set (X ≃ᵢ X)) :=
    if v.frame t x ∈ A then v.frame t x else Classical.epsilon (· ∈ A)
  have mem s : pick (choices v s) ∈ choices v s := by
    unfold pick
    split
    · assumption
    · apply Classical.epsilon_spec
      obtain ⟨y, hy⟩ := hp.surj (v.b s)
      exact ⟨_, y, hy, rfl⟩
  obtain ⟨g, lc, eq, rg⟩ := extend v.cap ((choices_lc hp v).comp pick)
  refine ⟨g, lc, fun s => (eq s).symm ▸ mem s, ?_, (eq t).trans
    (ite_eq_left (show v.frame t x ∈ choices v t from ⟨x, e.symm, rfl⟩))⟩
  intro y
  obtain ⟨s, hs⟩ := rg (mem_range_self y)
  obtain ⟨z, hz, h⟩ := mem s
  rw [← hs, comp_apply, ← h]
  exact v.w s z (Eq.symm hz)

structure Factor (v w : GeometricSystem ρ) where
  map : v.T → w.T
  finite : FiniteHol map
  comm (s) : w.b (map s) = v.b s
  cap : v.cap.X → w.cap.X
  prolong : Prolong v.cap w.cap map cap
  g : v.cap.X → X ≃ᵢ X
  lc : IsLocallyConstant g
  maps (y) : WMap (g y)
  gauge (s x) : v.b s = p x →
    g (v.cap.ι s) * w.frame (map s) x = v.frame s x

lemma Berth.factor [IsSurface S] (hp : Reg p) (v : GeometricSystem ρ)
    {r : Roof p} (br : Berth ρ r) (ker : ρ.ker ≤ r.ψ.ker)
    {t x} (e : v.b t = p x) :
    ∃ D : Factor v br.v, D.map t = r.q x ∧ D.g (v.cap.ι t) = v.frame t x := by
  obtain ⟨g, lc, picks, maps, pt⟩ := prefer hp v e
  choose σ k eq using picks
  change ∀ s, p (σ s) = v.b s at k
  let m := r.q ∘ σ
  have comm s : r.b (m s) = v.b s := (r.comm _).trans (k _)
  have hit s y (h : p y = v.b s) (hy : v.frame s y = g (v.cap.ι s)) :
      r.q y = m s := by
    obtain ⟨γ, rfl⟩ := hp.transitive ((k s).trans h.symm)
    have compat := v.compat γ s _ (k s).symm
    rw [hy, eq s] at compat
    have hker : r.ψ γ = 1 := ker (mul_eq_left.mp compat)
    rw [r.q_equiv, hker]
    rfl
  have ct : Continuous m := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨f, tf, hf⟩ := germ_lift hp.cover.isLocalHomeomorph (t := σ s)
      (by rw [k]; exact v.finite.hol.continuous.tendsto s)
    refine ((r.q_hol.continuous.tendsto _).comp tf).congr' ?_
    rw [IsLocallyConstant.iff_eventually_eq] at lc
    filter_upwards [hf,
      (v.cap.embed.continuous.tendsto s).eventually (lc _),
      (tendsto_id.prodMk_nhds tf).eventually (v.const _ _ (k s).symm)] with s' h h' c
    exact hit _ _ h ((c h.symm).trans ((eq s).trans h'.symm))
  have fin : FiniteHol m := by
    have co : r.b ∘ m = v.b := funext comm
    refine ⟨FiniteSurfaceMaps.hol_cancel r.b_hol r.b_reg.cover.isLocalHomeomorph ct
        (co.symm ▸ v.finite.hol),
      isProperMap_of_comp_of_t2 ct r.b_hol.continuous (co.symm ▸ v.finite.proper), ?_⟩
    exact fun y => (v.finite.finite (r.b y)).subset fun s h =>
      (comm s).symm.trans (congrArg r.b h)
  obtain ⟨z, hz, -⟩ := CoverCompactification.prolong fin.hol fin.proper v.cap r.cap
  refine ⟨⟨m, fin, comm, z, hz, g, lc, maps, ?_⟩, (hit _ _ e.symm pt.symm).symm, pt⟩
  intro s y h
  obtain ⟨γ, hγ⟩ := hp.transitive (h.symm.trans (k s).symm)
  have h' : br.v.frame (m s) y = ρ γ := by
    change br.f.g (r.q (σ s)) y = _
    rw [← hγ, br.f.value]
  rw [h', ← eq, ← v.compat γ s y h, hγ]

end EquivariantGeometry
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
