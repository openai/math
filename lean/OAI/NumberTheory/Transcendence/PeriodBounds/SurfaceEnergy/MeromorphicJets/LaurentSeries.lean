module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.Meromorphic
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEvaluation
public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Complex

/-!
# Laurent expansions of sections in local coordinates and frames

Uses extensively the prior OAI.NumberTheory.Transcendence Laurent series and Taylor series APIs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open LaurentSeries HahnSeries
open scoped PowerSeries

/-- A linear extension of Laurent series at zero. -/
def planeSeries : (ℂ → ℂ) →ₗ[ℂ] ℂ⸨X⸩ :=
  Classical.epsilon fun q => ∀ f, MeromorphicAt f 0 → AtZero (q f) f

lemma planeSeries_spec (f : ℂ → ℂ) (hf : MeromorphicAt f 0) :
    AtZero (planeSeries f) f := by
  let P : Submodule ℂ (ℂ → ℂ) :=
    { carrier := {f | MeromorphicAt f 0}
      zero_mem' := analyticAt_const.meromorphicAt
      add_mem' := fun h k => MeromorphicAt.add h k
      smul_mem' := fun c _ h => MeromorphicAt.mul analyticAt_const.meromorphicAt h }
  choose p hp using fun v : P => exists_atZero v.property
  let q : P →ₗ[ℂ] ℂ⸨X⸩ :=
    { toFun := p
      map_add' := fun u v => (hp _).unique ((hp u).add (hp v))
      map_smul' := fun c u => (hp _).unique ((hp u).mono fun _ hz => hz.smul c) }
  obtain ⟨r,hr⟩ := q.exists_extend
  have hex : ∃ q : (ℂ → ℂ) →ₗ[ℂ] ℂ⸨X⸩, ∀ f, MeromorphicAt f 0 → AtZero (q f) f := by
    refine ⟨r, fun f hf => ?_⟩
    have he : r f = p ⟨f,hf⟩ := LinearMap.congr_fun hr ⟨f,hf⟩
    rw [he]
    exact hp ⟨f,hf⟩
  exact Classical.epsilon_spec hex f hf

lemma planeSeries_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝[≠] 0] g) :
    planeSeries f = planeSeries g := by
  rw [← sub_eq_zero, ← map_sub]
  have ha : AtZero 0 (f - g) := AtZero.zero.congr (h.mono fun _ hy => (sub_eq_zero.mpr hy).symm)
  exact (planeSeries_spec _ ha.meromorphicAt).unique ha

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {i j k : ℤ}

/-- Laurent series of a section at x, in coordinate h (centered) and frame e. -/
def ls (h : S → ℂ) (x : S) (e : S → ℂ) : (S → ℂ) →ₗ[ℂ] ℂ⸨X⸩ :=
  planeSeries.comp
    ({ toFun := fun s => (s / e) ∘ zoom h x
       map_add' := fun _ _ => funext fun _ => add_div ..
       map_smul' := fun _ _ => funext fun _ => mul_div_assoc .. } : (S → ℂ) →ₗ[ℂ] (ℂ → ℂ))

/-- Coefficient in the series. -/
def cf (h : S → ℂ) (x : S) (e : S → ℂ) (k : ℤ) : (S → ℂ) →ₗ[ℂ] ℂ where
  toFun := fun s => (ls h x e s).coeff k
  map_add' := by simp
  map_smul' := by simp

lemma cf_eq : cf h x e k s = (ls h x e s).coeff k := rfl

lemma ls_congr (hh : Coord h x) (hs : s =ᶠ[𝓝[≠] x] t) :
    ls h x e s = ls h x e t :=
  planeSeries_congr ((hs.div (EventuallyEq.refl ..)).comp_tendsto hh.across')

lemma cf_congr (hh : Coord h x) (hs : s =ᶠ[𝓝[≠] x] t) :
    cf h x e k s = cf h x e k t := by
  rw [cf_eq, cf_eq, ls_congr hh hs]

namespace Line

lemma Mero.series (hs : L.Mero s x) (hh : Coord h x) (he : L.Frame e x) :
    AtZero (ls h x e s) ((s / e) ∘ zoom h x) :=
  planeSeries_spec _ (hs.read hh he)

lemma Mero.orderTop (hs : L.Mero s x) (hh : Coord h x) (he : L.Frame e x) :
    (ls h x e s).orderTop = L.ord s x :=
  (hs.series hh he).orderTop.trans (hs.ord hh he).symm

lemma Mero.low_iff (hs : L.Mero s x) (hh : Coord h x) (he : L.Frame e x) :
    L.Low s x k ↔ ∀ i, i < k → cf h x e i s = 0 := by
  simp_rw [cf_eq]
  rw [← hasOrder_iff, HasOrder, hs.orderTop hh he]
  exact ⟨Low.le, fun h => ⟨hs,h⟩⟩

lemma Low.order (hs : L.Low s x k) (hh : Coord h x) (he : L.Frame e x) :
    HasOrder (ls h x e s) k := by
  rw [HasOrder,hs.mero.orderTop hh he]; exact hs.le

lemma Low.zero (hs : L.Low s x k) (hh : Coord h x) (he : L.Frame e x) (hi : i < k) :
    cf h x e i s = 0 :=
  (hs.order hh he).coeff_eq_zero hi

lemma Low.succ_iff (hs : L.Low s x k) (hh : Coord h x) (he : L.Frame e x) :
    L.Low s x (k+1) ↔ cf h x e k s = 0 := by
  refine ⟨fun h => h.zero hh he (by omega), fun hz => (hs.mero.low_iff hh he).mpr ?_⟩
  intro i hi
  obtain hi|rfl := (show i ≤ k by omega).lt_or_eq
  · exact hs.zero hh he hi
  · exact hz

lemma Step.coeff_ne (hs : L.Step s x k) (hh : Coord h x) (he : L.Frame e x) :
    cf h x e k s ≠ 0 :=
  mt (hs.low.succ_iff hh he).mpr hs.not_low

lemma Regular.ls_eq (hs : L.Regular s x) (hh : Coord h x) (he : L.Frame e x) :
    ls h x e s = (taylorSeries 0 ((s / e) ∘ zoom h x) : ℂ⟦X⟧) :=
  (hs.mero.series hh he).unique (AtZero.taylor ((read_reg hh he).mp hs))

lemma Regular.cf_nat (hs : L.Regular s x) (hh : Coord h x) (he : L.Frame e x) (k : ℕ) :
    cf h x e k s = PowerSeries.coeff k (taylorSeries 0 ((s / e) ∘ zoom h x)) := by
  rw [cf_eq,hs.ls_eq hh he,coeff_coe_powerSeries]

lemma Regular.value (hs : L.Regular s x) (hh : Coord h x) (he : L.Frame e x) :
    cf h x e 0 s = s x / e x := by
  simpa [hh.zero] using hs.cf_nat hh he 0

/-! ### Products -/

-- `e` may represent even a nonstandard local frame.
lemma ls_unique {v : ℂ⸨X⸩} (hv : AtZero v ((s / e) ∘ zoom h x)) :
    ls h x e s = v :=
  (planeSeries_spec _ hv.meromorphicAt).unique hv

variable {a b : S → ℂ}

lemma ls_prod_of (hh : Coord h x) (ha : L.Frame a x) (hb : M.Frame b x)
    (hs : L.Mero s x) (ht : M.Mero t x) (he : e =ᶠ[𝓝[≠] x] a * b) :
    ls h x e (s * t) = ls h x a s * ls h x b t := by
  refine ls_unique (((hs.series hh ha).mul (ht.series hh hb)).congr ?_)
  filter_upwards [hh.across'.eventually he] with z hz
  simp only [Pi.mul_apply,Function.comp_apply,Pi.div_apply,hz,div_mul_div_comm]

lemma ls_mul (hh : Coord h x) (he : L.Frame e x) (hf : (bare S).Mero f x) (hs : L.Mero s x) :
    ls h x e (f * s) = ls h x 1 f * ls h x e s :=
  ls_prod_of hh bare_frame he hf hs (by rw [one_mul])

lemma ls_pair (d : L.Dual M) (hh : Coord h x) (he : L.Frame e x)
    (hs : L.Mero s x) (ht : M.Mero t x) :
    ls h x (dh h) (s * t) = ls h x e s * ls h x (dh h / e) t :=
  ls_prod_of hh he (d _ _ _ he hh) hs ht <|
    (he.ev_ne.filter_mono nhdsWithin_le_nhds).mono fun _ hn => (mul_div_cancel₀ _ hn).symm

/-! ### Monomials -/

def mono (h : S → ℂ) (x : S) (e : S → ℂ) (k : ℤ) : S → ℂ :=
  delta h x ^ k * e

omit [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] in
lemma polar_eq (h e : S → ℂ) (x : S) (l : ℕ) :
    polarMono h e x l = mono h x e (-l-1) := by
  funext y
  rw [mono, show - (l:ℤ)-1 = -(((l+1 : ℕ) : ℤ)) by omega, zpow_neg,zpow_natCast,
    mul_comm]
  exact div_eq_mul_inv ..

lemma step_mono (hh : Coord h x) (he : L.Frame e x) (k : ℤ) :
    L.Step (mono h x e k) x k := by
  simpa [mono] using (delta_zpow hh k).mul he.step

lemma step_polar (hh : Coord h x) (he : L.Frame e x) (l : ℕ) :
    L.Step (polarMono h e x l) x (-l-1) := by
  rw [polar_eq]
  exact step_mono hh he _

lemma ls_mono (hh : Coord h x) (he : L.Frame e x) (k : ℤ) :
    ls h x e (mono h x e k) = single k 1 := by
  refine ls_unique ((AtZero.single k 1).congr (Eventually.filter_mono nhdsWithin_le_nhds ?_))
  filter_upwards [hh.left,hh.across.eventually he.ev_ne] with z hz hn
  simp [mono, hn, hz]

lemma cf_mono (hh : Coord h x) (he : L.Frame e x) (i k : ℤ) :
    cf h x e i (mono h x e k) = if i = k then 1 else 0 := by
  rw [cf_eq,ls_mono hh he,coeff_single]
  split <;> simp [*]

lemma ls_polar (hh : Coord h x) (he : L.Frame e x) (l : ℕ) :
    ls h x e (polarMono h e x l) = single (-(l:ℤ)-1) 1 := by
  rw [polar_eq,ls_mono hh he]

lemma cf_polar (hh : Coord h x) (he : L.Frame e x) (i : ℤ) (l : ℕ) :
    cf h x e i (polarMono h e x l) = if i = -l-1 then 1 else 0 := by
  rw [polar_eq,cf_mono hh he]

lemma mero_induction (hh : Coord h x) (he : L.Frame e x) {P : (S → ℂ) → Prop}
    (safe : ∀ u, L.Safe u x → P u)
    (step : ∀ u, L.Mero u x → P u → ∀ (l : ℕ) (a : ℂ), P (u + a • polarMono h e x l))
    (s : S → ℂ) (hs : L.Mero s x) : P s := by
  obtain ⟨k,hk⟩ := hs.low
  obtain ⟨n,hn⟩ : ∃ n : ℕ, L.Low s x (-n) := ⟨(-k).toNat,hk.mono (by omega)⟩
  clear hk hs k
  induction n generalizing s with
  | zero => exact safe s hn
  | succ n ih =>
    rw [show -((n+1 : ℕ) : ℤ) = -n-1 by omega] at hn
    let a := cf h x e (-n-1) s
    have hu : L.Low (s - a • polarMono h e x n) x (-n) := by
      have h' := (hn.sub ((step_polar hh he n).low.smul a)).succ_iff hh he
      simpa using h'.mpr (by simp [cf_polar hh he,a])
    simpa using step _ hu.mero (ih _ hu) n a

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
