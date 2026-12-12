module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CDom
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CAngle
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeForms
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.HPlot
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces

/-!
# The archimedean tower (spec)

Compactified full-level curves, with simple parametrization of complex
points and cusps, action, component description, and Eichler–Shimura.
In particular, input for the Lefschetz argument in JL.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Filter Topology UpperHalfPlane Analytic Betti

/-- The uniformization data, without maps between levels. -/
structure BareHol where
  X : Lvl → Type
  [topology (m : Lvl) : TopologicalSpace (X m)]
  [plots (m : Lvl) : Plots (X m)]
  [compact (m : Lvl) : CompactSpace (X m)]
  dim (m : Lvl) : PureDim (X m) 1
  regular (m : Lvl) : BettiRegular (X m)
  finite (m : Lvl) : MVFinite (X m)
  point (m : Lvl) : GLAd → ℍ → X m
  cusp (m : Lvl) : GLAd → X m
  vol (m : Lvl) : X m → (ZMod m.val)ˣ
  point_eq {m : Lvl} {a b : GLAd} {z w : ℍ} :
    point m a z = point m b w ↔
      ∃ γ : GLQr, w = GLQr.real γ • z ∧ ∃ k ∈ K m, b = GLQr.ad γ * a * k
  cusp_eq {m : Lvl} {a b : GLAd} :
    cusp m a = cusp m b ↔
      ∃ γ : GLQr, γ.val 1 0 = 0 ∧ ∃ k ∈ K m, b = GLQr.ad γ * a * k
  point_ne_cusp (m a z b) : point m a z ≠ cusp m b
  cover {m} (x : X m) : (∃ a z, point m a z = x) ∨ (∃ a, cusp m a = x)
  neat {m : Lvl} {a : GLAd} {z : ℍ} {γ : GLQr} :
    GLQr.real γ • z = z → a⁻¹ * GLQr.ad γ * a ∈ K m → γ = 1
  chart (m a z) : HolIsoAt (point m a) z
  finite_cusp (m) : (Set.range (cusp m)).Finite
  limit (m a) : Tendsto (point m a) atImInfty (𝓝 (cusp m a))
  continuous_vol (m) : Continuous (vol m)
  vol_point (m a z) : vol m (point m a z) = angle m.val a
  fiber (m v) : IsPathConnected {x | vol m x = v}

attribute [instance] BareHol.topology BareHol.plots BareHol.compact

/-- The archimedean tower, before Eichler–Shimura. -/
structure HolTower extends BareHol where
  act {m n : Lvl} {g : GLAd} (h : Dom m n g) : C(X n, X m)
  act_point {m n g} (h : Dom m n g) (a z) :
    act h (point n a z) = point m (a*g) z
  hol {m n g} (h : Dom m n g) (x) : HolAt (act h) x

/-- Archimedean tower with Eichler–Shimura (both pieces). -/
structure Hol extends HolTower where
  es (m : Lvl) : cohom ℂ (X m) 1 ≃ₗ[ℂ] (Fin 2 → (A.rep 2).Fixed (K m))
  es_pull {m n g} (h : Dom m n g) (x i) :
    (es n (pullH ℂ (act h) 1 x) i).val = (A.rep 2).ρ g (es m x i)

/-- Existence node. -/
def HolCurves := Nonempty Hol

/-! ## Elementary API -/

namespace BareHol
variable (B : BareHol) {m : Lvl}

instance (m) : T2Space (B.X m) := (B.regular m).t2

instance (m) : CManifold (B.X m) := (B.dim m).cManifold

@[elab_as_elim]
lemma cases {p : B.X m → Prop} (x : B.X m)
    (point : ∀ a z, p (B.point m a z))
    (cusp : ∀ a, p (B.cusp m a)) : p x := by
  rcases B.cover x with ⟨a,z,rfl⟩ | ⟨a,rfl⟩
  · exact point a z
  · exact cusp a

lemma induction {p : B.X m → Prop} (x : B.X m)
    (closed : IsClosed {y | p y})
    (point : ∀ a z, p (B.point m a z)) : p x :=
  B.cases x point fun a => closed.mem_of_tendsto (B.limit m a) (.of_forall (point a))

lemma vol_cusp (m a) : B.vol m (B.cusp m a) = angle m.val a :=
  tendsto_nhds_unique ((B.continuous_vol m).continuousAt.tendsto.comp (B.limit m a))
    (tendsto_const_nhds.congr (fun z => (B.vol_point m a z).symm))

lemma vol_surjective (m) : Function.Surjective (B.vol m) :=
  fun v => (B.fiber m v).nonempty

lemma joined_iff (x y : B.X m) : Joined x y ↔ B.vol m x = B.vol m y := by
  constructor
  · rintro ⟨p⟩
    exact (isPreconnected_range ((B.continuous_vol m).comp p.continuous)).subsingleton
      ⟨0, by simp⟩ ⟨1, by simp⟩
  · intro h
    exact ((B.fiber m _).joinedIn x h y rfl).joined

lemma continuous_point (m a) : Continuous (B.point m a) :=
  continuous_iff_continuousAt.mpr fun z => (B.chart m a z).holAt.continuousAt

lemma point_ad (m a z) (γ : GLQr) :
    B.point m (GLQr.ad γ * a) (GLQr.real γ • z) = B.point m a z :=
  (B.point_eq.mpr ⟨γ,rfl,1,one_mem _,by simp⟩).symm

lemma point_right (a z) {k} (hk : k ∈ K m) :
    B.point m (a*k) z = B.point m a z :=
  (B.point_eq.mpr ⟨1,by simp,k,hk,by simp⟩).symm

end BareHol

namespace HolTower
variable (B : HolTower) {l m n : Lvl} {g g' : GLAd}

lemma act_cusp (h : Dom m n g) (a) :
    B.act h (B.cusp n a) = B.cusp m (a*g) :=
  tendsto_nhds_unique ((B.act h).continuous.continuousAt.tendsto.comp (B.limit n a))
    ((B.limit ..).congr (fun z => (B.act_point h a z).symm))

lemma vol_act (h : Dom m n g) (x) :
    B.vol m (B.act h x) = ZMod.unitsMap (show m.val ∣ n.val from h.le) (B.vol n x) * angle m.val g := by
  cases x using B.toBareHol.cases
  · rw [B.act_point, B.vol_point, B.vol_point, reduce_angle, map_mul]
  · rw [B.act_cusp, B.vol_cusp, B.vol_cusp, reduce_angle, map_mul]

lemma act_one (m) : B.act (Dom.one (le_refl m)) = .id _ := by
  apply ContinuousMap.ext; intro x
  cases x using B.toBareHol.cases <;> simp [act_point,act_cusp]

lemma act_mul (h : Dom m n g) (h' : Dom l m g') :
    B.act (h.mul h') = (B.act h').comp (B.act h) := by
  apply ContinuousMap.ext; intro x
  cases x using B.toBareHol.cases <;> simp [act_point,act_cusp,mul_assoc]

lemma act_surjective (h : Dom m n g) : Function.Surjective (B.act h) := by
  intro y
  cases y using B.toBareHol.cases with
  | point a z => exact ⟨B.point n (a*g⁻¹) z, by simp [act_point]⟩
  | cusp a => exact ⟨B.cusp n (a*g⁻¹), by simp [act_cusp]⟩

lemma of_act_point (h : Dom m n g) {x a z}
    (e : B.act h x = B.point m a z) :
    ∃ k ∈ K m, x = B.point n (a*k*g⁻¹) z := by
  cases x using B.toBareHol.cases with
  | cusp b => exact False.elim (B.point_ne_cusp _ _ _ _ (e.symm.trans (B.act_cusp h b)))
  | point b w =>
    obtain ⟨γ,rfl,k,hk,ha⟩ := B.point_eq.mp ((B.act_point h _ _).symm.trans e)
    refine ⟨k⁻¹, inv_mem hk, ?_⟩
    simp [ha, mul_assoc, B.point_ad]

lemma act_holIsoAt (h : Dom m n g) (a z) : HolIsoAt (B.act h) (B.point n a z) :=
  (B.chart n a z).comp_iff.mp
    ((B.chart m (a*g) z).congr (.of_forall fun w => (B.act_point h a w).symm))

end HolTower

end OAI.NumberTheory.Transcendence.Modularity.LLC
