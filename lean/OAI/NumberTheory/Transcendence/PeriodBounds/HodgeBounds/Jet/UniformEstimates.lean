module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.CoverPoints
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Meromorphic


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open SurfaceMetric Lift SurfaceEnergy.MeromorphicJets Line TopologicalSpace Filter _root_.Topology

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U} {r : Roof p}

lemma pole_tile [IsSurface S] {f : S → ℂ} {k : ℤ} (c : Tile S) {z} (hz : z ∈ c.source)
    (h : (bare S).Low f (c z) k) :
    MeromorphicAt (f ∘ c) z ∧ (k : WithTop ℤ) ≤ meromorphicOrderAt (f ∘ c) z := by
  let f' := f ∘ zoom c.symm (c z)
  have u := coords c (c.map_source hz)
  have eq : f ∘ c =ᶠ[𝓝[≠] z] f' ∘ (· - z) := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [c.open_source.eventually_mem hz,
      (c.continuousAt hz).eventually u.right] with w hw hw'
    change f (c w) = f _
    simpa [delta, c.left_inv hz, c.left_inv hw] using congrArg f hw'.symm
  have hm : MeromorphicAt f' (z - z) := by
    rw [sub_self]; exact (bare_read u).mp h.mero
  have ha : AnalyticAt ℂ (· - z) z := analyticAt_id.sub analyticAt_const
  refine ⟨(hm.comp_analyticAt (g := (· - z)) ha).congr eq.symm, ?_⟩
  rw [meromorphicOrderAt_congr eq,
    meromorphicOrderAt_comp_of_deriv_ne_zero ha (by simp), sub_self]
  exact h.le.trans (bare_ord h.mero u).le

/-- Scalar condition. -/
structure Stamp (r : Roof p) (f : r.T → ℂ) (n : ℕ) : Prop where
  hol : Hol f
  low (x) : (bare _).Low (Function.extend r.cap.ι f (fun _ => 0)) x (-n)

lemma kept_iff {f : r.T → ℂ} : Kept r f ↔ ∃ n, Stamp r f n := by
  constructor
  · rintro ⟨hol,n,h⟩
    refine ⟨n,hol,fun x => ?_⟩
    -- as in Watermark
    have hf := h _ _ (chart x).source
    have hm := (bare_read (chart x)).mpr hf.1
    exact ⟨hm,(bare_ord hm (chart x)).symm ▸ hf.2⟩
  · rintro ⟨n,h⟩
    exact ⟨h.hol,n,fun c _ hz => pole_tile c hz (h.low _)⟩

lemma Stamp.mono {f : r.T → ℂ} {n m} (h : Stamp r f n) (hle : n ≤ m) :
    Stamp r f m :=
  ⟨h.hol,fun x => (h.low x).mono (by omega)⟩

variable {I : Type}

lemma Stamp.mix (s : Finset I) (f : I → r.T → ℂ)
    {n} (h : ∀ i ∈ s, Stamp r (f i) n)
    (m : I → ℂ) (g : r.T → ℂ) (hg : ∀ x, g x = ∑ i ∈ s, f i x * m i) :
    Stamp r g n where
  hol := by rw [funext hg]; exact ContMDiff.sum fun i hi => (h i hi).hol.mul contMDiff_const
  low x := by
    have e : Function.extend r.cap.ι g (fun _ => 0) =
        ∑ i ∈ s, m i • Function.extend r.cap.ι (f i) (fun _ => 0) := by
      funext y
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply,smul_eq_mul]
      by_cases hy : ∃ x, r.cap.ι x = y
      · simp [Function.extend,hy,hg,mul_comm]
      · simp [Function.extend,hy]
    rw [e]
    exact low_sum fun i hi => ((h i hi).low x).smul _

lemma Stamp.mast {R V : Type} (s : Finset I) (f : I → r.T → ℂ)
    {n} (h : ∀ i ∈ s, Stamp r (f i) n)
    (m : I → Matrix R V ℂ) {F} (hF : ∀ x, F x = ∑ i ∈ s, f i x • m i) :
    Mast r n F := by
  have each a b : Stamp r (fun x => F x a b) n :=
    mix s f h (fun i => m i a b) _ fun x => by simp [hF, Matrix.sum_apply]
  exact ⟨fun a b => (each a b).hol,
    fun a b c _ hz => pole_tile c hz ((each a b).low _)⟩

open scoped Matrix.Norms.L2Operator

lemma mix_le {R V : Type} [Fintype R] [Fintype V] [DecidableEq R] [DecidableEq V]
    (s : Finset I) (f : I → ℂ)
    (m : I → Matrix R V ℂ) (hm : ∀ i ∈ s, ‖m i‖ ≤ 1) :
    ‖∑ i ∈ s, f i • m i‖ ≤ ∑ i ∈ s, ‖f i‖ := by
  refine norm_sum_le_of_le _ fun i hi => ?_
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hm i hi)

variable {J : Type} [Finite J]

lemma common_pole (s : J → Finset I) {f : J → I → r.T → ℂ}
    (h : ∀ j i, i ∈ s j → Kept r (f j i)) :
    ∀ᶠ n in atTop, ∀ j i, i ∈ s j → Stamp r (f j i) n := by
  refine eventually_all.mpr fun j => (eventually_all_finset (s j)).mpr fun i hi => ?_
  obtain ⟨n,t⟩ := kept_iff.mp (h j i hi)
  exact (eventually_ge_atTop n).mono fun _ => t.mono

lemma common_bound (s : J → Finset I) {f : J → I → r.T → ℂ}
    (h : ∀ j i, i ∈ s j → Kept r (f j i))
    (K : Set r.T) (hk : IsCompact K) :
    ∀ᶠ B in atTop, ∀ j x, x ∈ K → ∑ i ∈ s j, ‖f j i x‖ ≤ B := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨B,hB⟩ := (hk.image <|
    continuous_finsetSum (s j) fun i hi => (h j i hi).1.continuous.norm).bddAbove
  exact (eventually_ge_atTop B).mono fun b hb x hx => (hB ⟨x,hx,rfl⟩).trans hb

/-- A single badge on a finite family of finite palettes. -/
theorem club (r : Roof p) (s : J → Finset I) (f g : J → I → r.T → ℂ)
    (hf : ∀ j i, i ∈ s j → Kept r (f j i)) (hg : ∀ j i, i ∈ s j → Kept r (g j i)) :
    ∃ b : Badge r,
      ∀ (j : J) {R V : Type} [Fintype R] [Fintype V] [DecidableEq R] [DecidableEq V]
        {ρ : deck r.b → Matrix R R ℂ}
        {F : r.T → Matrix R V ℂ} {G : r.T → Matrix V R ℂ}
        (m : I → Matrix R V ℂ) (n : I → Matrix V R ℂ),
      (∀ i ∈ s j, ‖m i‖ ≤ 1) → (∀ i ∈ s j, ‖n i‖ ≤ 1) →
      (∀ y, F y = ∑ i ∈ s j, f j i y • m i) →
      (∀ y, G y = ∑ i ∈ s j, g j i y • n i) →
      (∀ x, F x * G x = 1) →
      (∀ (γ : deck r.b) x, F (γ.val x) = ρ γ * F x) →
      (∀ (γ : deck r.b) x, G (γ.val x) * ρ γ = G x) →
      b.Covers ρ F G := by
  obtain ⟨N,tf,tg⟩ := ((common_pole s hf).and (common_pole s hg)).exists
  choose! B Bf Bg using fun K hk =>
    ((common_bound s hf K hk).and (common_bound s hg K hk)).exists
  refine ⟨⟨N,fun K => B K + B K⟩,?_⟩
  intro j R V _ _ _ _ ρ F G m n hm hn hF hG inv eF eG
  refine ⟨⟨Stamp.mast _ _ (tf j) m hF, Stamp.mast _ _ (tg j) n hG,
    inv,eF,eG⟩,?_⟩
  intro K hk x hx
  rw [hF,hG]
  exact add_le_add ((mix_le _ _ m hm).trans (Bf K hk j x hx))
    ((mix_le _ _ n hn).trans (Bg K hk j x hx))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
end

/-!
# Meromorphy of coefficients

Via TameFn (Curves.Cover). Charted compactification and
orders via Fee.Portage world and SchwarzBounds. For either H4 or H6b,
the regular functions on the open have tame growth as soon as
the base coordinate extends meromorphically. We get uniform
bounds on pole orders using compactness.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Keeps

open SurfaceMetric Curves SurfaceEnergy.MeromorphicJets SurfaceEnergy.MeromorphicJets.Line TopologicalSpace Filter _root_.Topology Function Set

variable {U : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → U} {r : Roof p} {f : r.T → ℂ}

lemma meromorphic_of_tame
    (hf : TameFn (Subtype.val ∘ r.b) f)
    {s : ℂ → r.T} {z : ℂ} (hs : ∀ᶠ w in 𝓝[≠] z, ContinuousAt s w)
    (hb : MeromorphicAt ((Subtype.val ∘ r.b) ∘ s) z) :
    MeromorphicAt (f ∘ s) z := by
  let d := fun w => w - z
  obtain ⟨n,hn⟩ := (OAI.NumberTheory.Transcendence.MumfordTate.M.RH.Moderate.pole_extend (d := d) (by fun_prop)
    (sub_self z) (hf.growth hb)).exists
  refine ⟨n, ?_⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt, ← nhdsNE_sup_pure, eventually_sup]
  refine ⟨?_, hn⟩
  filter_upwards [hs,hb.eventually_analyticAt] with w hw aw
  exact (((differentiableAt_id.sub_const z).pow _).mul (hf.hol hw aw).differentiableAt)

lemma tile (W : r.World) (hf : TameFn (Subtype.val ∘ r.b) f)
    (c : Tile r.cap.X) {z} (hz : z ∈ c.source) :
    MeromorphicAt (Function.extend r.cap.ι f (fun _ => 0) ∘ c) z := by
  let s := invFun r.cap.ι ∘ c
  have inside : ∀ᶠ w in 𝓝[≠] z, c w ∈ range r.cap.ι := by
    change range r.cap.ι ∈ map c (𝓝[≠] z)
    rw [map_punct c.toOpenPartialHomeomorph hz]
    exact nhdsNE_le_cofinite _ (mem_cofinite.mpr r.cap.finite)
  have eq : r.cap.ι ∘ s =ᶠ[𝓝[≠] z] c := inside.mono fun _ => invFun_eq
  have hs : ∀ᶠ w in 𝓝[≠] z, ContinuousAt s w := by
    filter_upwards [eventually_nhdsNE_eventually_nhds_iff.mpr eq,
      eventually_nhdsWithin_of_eventually_nhds (c.open_source.eventually_mem hz)] with w hw ws
    exact r.cap.embed.isInducing.continuousAt_iff.mpr
      ((c.continuousAt ws).congr_of_eventuallyEq hw)
  have hb : MeromorphicAt ((Subtype.val ∘ r.b) ∘ s) z :=
    (W.mero c hz).congr <| eq.mono fun w hw => by
      dsimp only [comp_apply] at *
      rw [← hw,W.coord]
  refine (meromorphic_of_tame hf hs hb).congr (eq.mono fun w hw => ?_)
  dsimp only [comp_apply] at *
  rw [← hw,r.cap.embed.injective.extend_apply]

lemma uniform_low [IsSurface S] [CompactSpace S] {g : S → ℂ}
    (hg : ∀ x, (bare S).Mero g x) :
    ∃ n : ℕ, ∀ x, (bare S).Low g x (-n) := by
  have : ∀ᶠ n : ℕ in atTop, ∀ x ∈ {x | ¬ (bare S).Regular g x}, (bare S).Low g x (-n) := by
    refine (eventually_all_finite (finite_bad hg)).mpr fun x _ => ?_
    obtain ⟨k,hk⟩ := (hg x).low
    exact (eventually_ge_atTop (-k).toNat).mono fun _ hn => hk.mono (by omega)
  obtain ⟨n,hn⟩ := this.exists
  classical
  exact ⟨n,fun x => if h : (bare S).Regular g x then h.safe.mono (by omega) else hn x h⟩

lemma kept (W : r.World) (hf : TameFn (Subtype.val ∘ r.b) f) : Kept r f := by
  obtain ⟨n,hn⟩ := uniform_low fun x =>
    (bare_read (chart x)).mpr (tile W hf _ (chart x).source)
  refine kept_iff.mpr ⟨n,fun x => ?_,hn⟩
  let c := Tile.here x
  have hx : x ∈ c.target := Tile.mem_here x
  exact (read_hol' c hx).mpr (hf.hol (c.continuousAt (c.map_target hx))
    ((read_hol' c hx).mp ((contMDiff_subtype_val.comp r.b_hol) _)))

public theorem of_prerequisites [Portage] : Keeps := by
  intro U S _ _ p r L hL A e ce he v
  have W := Portage.world r (by
    rw [hL]
    change ((↑(L.poles (.id _)) : Set ℂ)ᶜ)ᶜ.Finite
    rw [compl_compl]
    exact Finset.finite_toSet _)
  exact kept W ((A.tame_eval _ v).comp ce he)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Keeps
