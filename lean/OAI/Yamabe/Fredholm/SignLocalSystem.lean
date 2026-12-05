module

import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Algebra.Torsor.Basic
public import Mathlib.Topology.UnitInterval

namespace OAI

/-!
# A local system of signs

Over the good subset of the base (need not be open), identify nearby torsors
coherently. Packed convergence and section terminology, also for filters.
No bundled topology on a total space is needed.
-/

@[expose] public section

namespace Yamabe.Fredholm

open Set Filter Topology

/-- Data for a sign local system. Use `SignBundle.Coherent` for the laws. -/
structure SignBundle {B : Type*} (P : B → Type*) where
  admissible : B → Prop
  identify : (x y : B) → P y ≃ P x

namespace SignBundle

variable {B : Type*} {P : B → Type*} [TopologicalSpace B] (D : SignBundle P)

structure Coherent [∀ b, Torsor ℤˣ (P b)] : Prop where
  identify_smul (x y : B) (s : ℤˣ) (o : P y) : D.identify x y (s • o) = s • D.identify x y o
  refl {x : B} (h : D.admissible x) (o : P x) : D.identify x x o = o
  local_trans {x : B} (h : D.admissible x) :
    ∀ᶠ y in 𝓝 x, D.admissible y → ∀ᶠ z in 𝓝 y, D.admissible z →
      ∀ o, D.identify x y (D.identify y z o) = D.identify x z o

variable {X Y : Type*}

/-- Convergence in a local system along a convergent family in the good locus. -/
structure Converges (l : Filter X) (f : X → B) (s : (i : X) → P (f i)) (b : B) (o : P b) :
    Prop where
  admissible : D.admissible b
  eventually_admissible : ∀ᶠ i in l, D.admissible (f i)
  tends : Tendsto f l (𝓝 b)
  agrees : ∀ᶠ i in l, D.identify b (f i) (s i) = o

/-- Continuity over an entire domain. -/
def ContinuousSection [TopologicalSpace X] (f : X → B) (s : (i : X) → P (f i)) : Prop :=
  ∀ i, D.Converges (𝓝 i) f s (f i) (s i)

/-- Continuity over a subset. -/
def ContinuousSectionOn [TopologicalSpace X] (f : X → B) (s : (i : X) → P (f i)) (u : Set X) : Prop :=
  ∀ i ∈ u, D.Converges (𝓝[u] i) f s (f i) (s i)

variable {D} {l : Filter X} {f : X → B} {s t : (i : X) → P (f i)} {b : B} {o p : P b}

theorem Converges.mono {l' : Filter X} (h : D.Converges l f s b o) (hl : l' ≤ l) :
    D.Converges l' f s b o :=
  ⟨h.admissible, h.eventually_admissible.filter_mono hl, h.tends.mono_left hl, h.agrees.filter_mono hl⟩

theorem Converges.comp {m : Filter Y} {g : Y → X} (h : D.Converges l f s b o) (hg : Tendsto g m l) :
    D.Converges m (fun i => f (g i)) (fun i => s (g i)) b o :=
  ⟨h.admissible, hg.eventually h.eventually_admissible, h.tends.comp hg, hg.eventually h.agrees⟩

theorem Converges.eq [l.NeBot] (h : D.Converges l f s b o) (hp : D.Converges l f s b p) : o = p :=
  let ⟨_, ha, hb⟩ := (h.agrees.and hp.agrees).exists
  ha.symm.trans hb

theorem Converges.congr (h : D.Converges l f s b o) (he : ∀ᶠ i in l, s i = t i) :
    D.Converges l f t b o :=
  { h with agrees := by filter_upwards [h.agrees, he] with i hi he using he ▸ hi }

theorem Converges.eventually_eq_iff (h : D.Converges l f s b o) (hp : D.Converges l f t b p) :
    ∀ᶠ i in l, s i = t i ↔ o = p := by
  filter_upwards [h.agrees, hp.agrees] with i hs ht
  rw [← hs, ← ht, Equiv.apply_eq_iff_eq]

theorem Converges.sup {l' : Filter X} (h : D.Converges l f s b o) (h' : D.Converges l' f s b o) :
    D.Converges (l ⊔ l') f s b o :=
  ⟨h.admissible, eventually_sup.mpr ⟨h.eventually_admissible, h'.eventually_admissible⟩,
   tendsto_sup.mpr ⟨h.tends,h'.tends⟩, eventually_sup.mpr ⟨h.agrees,h'.agrees⟩⟩

section Signed
variable [∀ b, Torsor ℤˣ (P b)]

theorem Converges.smul (h : D.Converges l f s b o) (hd : D.Coherent) (a : ℤˣ) :
    D.Converges l f (fun i => a • s i) b (a • o) :=
  { h with agrees := by filter_upwards [h.agrees] with i hi; rw [hd.identify_smul, hi] }

theorem Converges.ratio (h : D.Converges l f s b o) (hp : D.Converges l f t b p) (hd : D.Coherent) :
    ∀ᶠ i in l, s i /ₛ t i = (o /ₛ p : ℤˣ) := by
  filter_upwards [h.eventually_eq_iff (hp.smul hd (o /ₛ p))] with i hi
  rw [hi.mpr (by rw [sdiv_smul]), smul_sdiv]

theorem Coherent.const (hd : D.Coherent) (hb : D.admissible b) (l : Filter X) (o : P b) :
    D.Converges l (fun _ => b) (fun _ => o) b o :=
  ⟨hb, Eventually.of_forall fun _ => hb, tendsto_const_nhds,
    Eventually.of_forall fun _ => hd.refl hb o⟩

end Signed

section Continuity
variable [TopologicalSpace X] {u v : Set X}

theorem ContinuousSection.on (h : D.ContinuousSection f s) (u : Set X) :
    D.ContinuousSectionOn f s u :=
  fun i _ => (h i).mono nhdsWithin_le_nhds

theorem ContinuousSection.continuous (h : D.ContinuousSection f s) : Continuous f :=
  continuous_iff_continuousAt.mpr fun i => (h i).tends

theorem ContinuousSection.comp [TopologicalSpace Y] (h : D.ContinuousSection f s) {g : Y → X}
    (hg : Continuous g) :
    D.ContinuousSection (fun i => f (g i)) (fun i => s (g i)) :=
  fun i => (h (g i)).comp (hg.tendsto i)

theorem ContinuousSectionOn.mono (h : D.ContinuousSectionOn f s u) (hv : v ⊆ u) :
    D.ContinuousSectionOn f s v :=
  fun i hi => (h i (hv hi)).mono (nhdsWithin_mono i hv)

theorem ContinuousSectionOn.congr (h : D.ContinuousSectionOn f s u) (he : ∀ i ∈ u, s i = t i) :
    D.ContinuousSectionOn f t u := by
  intro i hi
  rw [← he i hi]
  exact (h i hi).congr (mem_of_superset self_mem_nhdsWithin (fun x hx => he x hx))

theorem on_univ_iff : D.ContinuousSectionOn f s univ ↔ D.ContinuousSection f s := by simp [ContinuousSectionOn, ContinuousSection]

theorem ContinuousSectionOn.closed_union (h : D.ContinuousSectionOn f s u)
    (h' : D.ContinuousSectionOn f s v) (hu : IsClosed u) (hv : IsClosed v) :
    D.ContinuousSectionOn f s (u ∪ v) := by
  intro i hi
  rw [nhdsWithin_union]
  by_cases hu' : i ∈ u
  · by_cases hv' : i ∈ v
    · exact (h i hu').sup (h' i hv')
    rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (show i ∉ closure v by rwa [hv.closure_eq]), sup_bot_eq]
    exact h i hu'
  rw [notMem_closure_iff_nhdsWithin_eq_bot.mp (show i ∉ closure u by rwa [hu.closure_eq]), bot_sup_eq]
  exact h' i (hi.resolve_left hu')

end Continuity

section Connected
variable [TopologicalSpace X] {u : Set X} {i j : X}

/-- Locally constant on connected set implies constant. -/
theorem lc_constant (hu : IsPreconnected u) (g : X → Y)
    (h : ∀ i ∈ u, ∀ᶠ j in 𝓝[u] i, g j = g i) (hi : i ∈ u) (hj : j ∈ u) : g i = g j := by
  let : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  refine hu.constant (fun i hi => tendsto_const_nhds.congr' ?_) hi hj
  exact (h i hi).mono fun _ => Eq.symm

theorem ContinuousSectionOn.unique (hs : D.ContinuousSectionOn f s u)
    (ht : D.ContinuousSectionOn f t u)
    (hu : IsPreconnected u) (hi : i ∈ u) (he : s i = t i) (hj : j ∈ u) : s j = t j :=
  Eq.mp (lc_constant hu (fun k => s k = t k)
    (fun k hk => ((hs k hk).eventually_eq_iff (ht k hk)).mono fun _ => propext) hi hj) he

theorem ContinuousSection.eq [PreconnectedSpace X] (hs : D.ContinuousSection f s)
    (ht : D.ContinuousSection f t) (he : s i = t i) :
    s = t :=
  funext fun _ => (hs.on _).unique (ht.on _) isPreconnected_univ (mem_univ i) he (mem_univ _)

end Connected

section Chart

/-- The triangle identity in the chart centered at `a`, as a germ at `b`. -/
def Chart (D : SignBundle P) (a b : B) : Prop :=
  ∀ᶠ c in 𝓝 b, D.admissible c → ∀ o, D.identify a b (D.identify b c o) = D.identify a c o

theorem Coherent.eventually_chart [∀ b, Torsor ℤˣ (P b)]
    (hd : D.Coherent) (hb : D.admissible b) :
    ∀ᶠ y in 𝓝 b, D.admissible y → D.Chart b y :=
  hd.local_trans hb

variable {a : B}

theorem Converges.identify_eq (h : D.Converges l f s b o) (hc : D.Chart a b) :
    ∀ᶠ i in l, D.identify a (f i) (s i) = D.identify a b o := by
  filter_upwards [h.agrees, h.tends.eventually hc, h.eventually_admissible] with i hi hc hg
  exact (hc hg _).symm.trans (congrArg _ hi)

theorem Chart.lim (hc : D.Chart a b) (hb : D.admissible b) (hg : ∀ᶠ i in l, D.admissible (f i))
    (ht : Tendsto f l (𝓝 b))
    (ha : ∀ᶠ i in l, D.identify a (f i) (s i) = D.identify a b o) : D.Converges l f s b o := by
  refine ⟨hb, hg, ht, ?_⟩
  filter_upwards [ha, ht.eventually hc, hg] with i hi hc hg
  exact (D.identify a b).injective ((hc hg _).trans hi)

theorem on_chart [TopologicalSpace X] {u : Set X} (a : B) (p : P a) (hc : ∀ i ∈ u, D.Chart a (f i))
    (h : ContinuousOn f u) (hg : ∀ i ∈ u, D.admissible (f i)) :
    D.ContinuousSectionOn f (fun i => (D.identify a (f i)).symm p) u := by
  intro i hi
  refine (hc i hi).lim (hg i hi) ?_ (h i hi) ?_
  · filter_upwards [self_mem_nhdsWithin] with j hj using hg j hj
  · exact Eventually.of_forall fun j => by simp

end Chart

end SignBundle
end Yamabe.Fredholm

end

end OAI
