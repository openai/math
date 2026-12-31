module

import OAI.NumberTheory.Langlands.UFrame.Saturation
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Drift

/-!
# Turret: indexing the outer frames for peak testers

An outer frame constructed elsewhere is a finite partition, with all
cells retained. Use laws for **every selector** of cells. Thus chamber
escalations never need to choose a finite slicing before fixing outer data.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Filter
open scoped Topology

structure Turret where
  T : Type
  U : UFrame T
  M : T → Type
  [ci : U.CI]
  [finite (t) : Finite (M t)]
  [has (t) : Nonempty (M t)]

namespace Turret

attribute [instance] ci finite has

variable (R : Turret)
variable {I : Type}

abbrev Pick := ∀ t, R.M t
abbrev Year (R : Turret) (I : Type) := R.T × I
abbrev frame (V : UFrame I) : UFrame (R.Year I) := R.U.prod V

abbrev Aperture := Drift R.U
abbrev Yaw := Sway R.U

/-- A finite family of requests at each Wheel year is routed via
its selector(s). -/
theorem split (V : UFrame I) {P : (y : R.Year I) → R.M y.1 → Prop} :
    (∀ᶠ y in (R.frame V).f, ∀ m, P y m) ↔
      ∀ k : R.Pick, ∀ᶠ y in (R.frame V).f, P y (k y.1) := by
  constructor
  · intro h k
    exact h.mono fun _ a => a _
  · intro h
    apply (UFrame.eventually_prod _).mpr
    have h' : ∀ᶠ t in R.U.f, ∀ m, ∀ᶠ i in V.f, P (t,i) m := by
      apply (UFrame.eventually_forall (X:=R.M) _).mpr
      exact fun k => h k
    exact h'.mono fun t e => eventually_all.mpr e

abbrev Long (g : R.T → ℕ) := Tendsto g R.U.f atTop

/-- Diagonal filter: all sufficiently slow diagonals going to infinity. -/
def slow : Filter (R.T → ℕ) where
  sets := {s | ∃ g, R.Long g ∧ ∀ f, R.Long f → f ≤ᶠ[R.U.f] g → f ∈ s}
  univ_sets := by
    obtain ⟨g,h⟩ := UFrame.CI.exists_tendsto R.U
    exact ⟨g,h,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨g,h,hg⟩ le
    exact ⟨g,h,fun _ p e => le (hg _ p e)⟩
  inter_sets := by
    rintro _ _ ⟨g,h,hg⟩ ⟨g',h',hg'⟩
    refine ⟨(fun t => min (g t) (g' t)), ?_, ?_⟩
    · exact tendsto_atTop.mpr fun n =>
        ((tendsto_atTop.mp h n).and (tendsto_atTop.mp h' n)).mono fun _ => le_min_iff.mpr
    · intro f l e
      exact ⟨hg _ l (e.mono fun _ h => (le_min_iff.mp h).1),
        hg' _ l (e.mono fun _ h => (le_min_iff.mp h).2)⟩

instance : R.slow.NeBot := by
  constructor
  intro eq
  have : ∅ ∈ R.slow := by rw [eq]; exact Filter.mem_bot
  obtain ⟨g,h,hg⟩ := this
  exact hg g h .rfl

instance : CountableInterFilter R.slow where
  countable_sInter_mem S hs h := by
    by_cases ne : S.Nonempty
    · obtain ⟨q,rfl⟩ := hs.exists_eq_range ne
      choose g hg hg' using fun n => h (q n) ⟨n,rfl⟩
      obtain ⟨d,l,e⟩ := R.U.diagonal (P := fun n t => ∀ k ≤ n, n ≤ g k t) (fun n =>
        (eventually_all_finite (Set.finite_Iic n)).mpr (fun k _ => tendsto_atTop.mp (hg k) n))
      refine ⟨d,l,fun f lf le => Set.mem_sInter.mpr ?_⟩
      rintro _ ⟨n,rfl⟩
      apply hg' n f lf
      exact (le.and (e.and (tendsto_atTop.mp l n))).mono
        fun _ ⟨le,e,x⟩ => le.trans (e _ le_rfl _ x)
    · rw [Set.not_nonempty_iff_eq_empty.mp ne, Set.sInter_empty]
      exact univ_mem

theorem long : ∀ᶠ d in R.slow, R.Long d := by
  obtain ⟨g,h⟩ := UFrame.CI.exists_tendsto R.U
  exact ⟨g,h,fun _ l _ => l⟩

theorem outer {P : ℕ → R.T → Prop} (h : ∀ᶠ n in atTop, ∀ᶠ t in R.U.f, P n t) :
    ∀ᶠ d in R.slow, ∀ᶠ t in R.U.f, P (d t) t := by
  obtain ⟨k,h⟩ := eventually_atTop.mp h
  obtain ⟨d,l,e⟩ := R.U.diagonal (P:=fun n t => k ≤ n → P n t) (fun n =>
    eventually_imp_distrib_left.mpr (h n))
  exact ⟨d,l,fun f lf le =>
    (le.and (e.and (tendsto_atTop.mp lf k))).mono fun _ ⟨le,e,x⟩ => e _ le x⟩

theorem step (V : UFrame I) {P : ℕ → R.Year I → Prop}
    (h : ∀ᶠ n in atTop, ∀ᶠ y in (R.frame V).f, P n y) :
    ∀ᶠ d in R.slow, ∀ᶠ y in (R.frame V).f, P (d y.1) y :=
  R.outer (P := fun n t => ∀ᶠ i in V.f, P n (t,i)) h

theorem diffuse {K : Set ℝ} (hc : IsCompact K) {j : R.T → ℚ}
    (h : ∀ᶠ t in R.U.f, (j t : ℝ) ∈ K) :
    ∃ a : R.Aperture, a.seq = j ∧ Drift.limitHom _ a ∈ K := by
  obtain ⟨r,x,y⟩ := isCompact_iff_ultrafilter_le_nhds.mp hc
    (R.U.ultra.map (fun t => (j t : ℝ))) (le_principal_iff.mpr h)

  let a : R.Aperture := ⟨j,r,y⟩
  have e : Drift.limitHom _ a = r := tendsto_nhds_unique (Drift.tendsto a) y
  exact ⟨a,rfl,e.symm ▸ x⟩

/-- Descend diagonalization through all drift apertures in a compact interval,
whenever the condition depends only on actual aperture at that outer index. -/
theorem drift {K : Set ℝ} (hc : IsCompact K) {P : ℕ → R.T → ℚ → Prop}
    (h : ∀ᶠ n in atTop, ∀ j : R.Aperture, Drift.limitHom _ j ∈ K →
      ∀ᶠ t in R.U.f, P n t (j.seq t)) :
    ∀ᶠ d in R.slow, ∀ᶠ t in R.U.f, ∀ j : ℚ, (j : ℝ) ∈ K → P (d t) t j := by
  apply R.outer (P := fun n t => ∀ j : ℚ, (j : ℝ) ∈ K → P n t j)
  filter_upwards [h] with n hn
  rw [UFrame.eventually_forall]
  intro j
  by_cases e : ∀ᶠ t in R.U.f, (j t : ℝ) ∈ K
  · obtain ⟨a,rfl,x⟩ := R.diffuse hc e
    exact (hn a x).mono fun _ p _ => p
  · rw [← Ultrafilter.eventually_not] at e
    exact e.mono fun _ p x => False.elim (p x)

/-- A typical descent, for all aperture sequences tending to `j`. -/
theorem yearDrift (V : UFrame I) {K : Set ℝ} {j : ℝ}
    (hc : IsCompact K) (hk : K ∈ 𝓝 j)
    {P : ℕ → (y : R.Year I) → R.M y.1 → ℚ → Prop}
    (h : ∀ᶠ n in atTop,
      ∀ (a : R.Aperture) (_ : Drift.limitHom _ a ∈ K) (k : R.Pick),
      ∀ᶠ y in (R.frame V).f, P n y (k y.1) (a.seq y.1)) :
    ∀ᶠ d in R.slow,
      ∀ (a : R.Aperture) (_ : Drift.limitHom _ a = j) (k : R.Pick),
      ∀ᶠ y in (R.frame V).f, P (d y.1) y (k y.1) (a.seq y.1) := by
  refine (R.drift hc (P := fun n t j => ∀ᶠ i in V.f, ∀ m, P n (t,i) m j) ?_).mono ?_
  · filter_upwards [h] with n hn a ha
    exact (R.split V (P := fun y m => P n y m (a.seq y.1))).mpr (hn a ha)
  · rintro d hd a rfl k
    rw [UFrame.eventually_prod]
    filter_upwards [hd, (Drift.tendsto a).eventually hk] with t h x
    exact (h _ x).mono fun _ b => b (k t)

end Turret

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
