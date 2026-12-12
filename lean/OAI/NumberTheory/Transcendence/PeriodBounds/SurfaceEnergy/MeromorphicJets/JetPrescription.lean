module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.AcyclicTwist

/-!
# High twists to kill H¹, for jet prescription
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Meets every component. -/
def Hits (u : Set S) : Prop := ∀ x, ∃ y ∈ connectedComponent x, y ∈ u

section
omit [ChartedSpace ℂ S]
lemma Hits.mono {u v : Set S} (h : Hits u) (e : u ⊆ v) : Hits v :=
  fun x => let ⟨y,hy,h⟩ := h x; ⟨y,hy,e h⟩

lemma ComponentwiseProper.hits {u : Set S} (h : ComponentwiseProper u) : Hits uᶜ := fun x => not_subset.mp (h.misses x)

lemma Hits.finite_subset {u : Set S} [LocallyConnectedSpace S] [CompactSpace S]
    (h : Hits u) : ∃ p : Finset S, Hits (p : Set S) ∧ (p : Set S) ⊆ u := by
  classical
  choose y hy hyu using show ∀ w : ConnectedComponents S,
      ∃ y : S, w = y ∧ y ∈ u by
    intro w
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe w
    obtain ⟨y,hy,h⟩ := h x
    exact ⟨y,ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hy),h⟩
  have hf := finite_range y
  refine ⟨hf.toFinset,?_⟩
  rw [Finite.coe_toFinset]
  exact ⟨fun x => ⟨y x,(ConnectedComponents.coe_eq_coe.mp (hy x)).symm ▸ mem_connectedComponent,
    mem_range_self _⟩, range_subset_iff.mpr hyu⟩

end

lemma Hits.small {u : Set S} [CompactSpace S] (h : Hits u) :
    ∃ p : Finset S, Hits (p : Set S) ∧ (p : Set S) ⊆ u :=
  letI := ChartedSpace.locallyConnectedSpace ℂ S
  h.finite_subset

namespace Line

variable [IsSurface S] [CompactSpace S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

/-- Bounded vanishing test on a set meeting components. -/
lemma hits_kill (L : Line S) {u : Set S} (h : Hits u) :
    ∃ n : ℕ, ∀ s, (∀ x, L.Regular s x) → (∀ x ∈ u, L.Low s x n) → s = 0 := by
  have := L.finite_globals
  let V (n : ℕ) : Submodule ℂ L.globals :=
    { carrier := {s | ∀ x ∈ u, L.Low s.val x n}
      zero_mem' := fun _ _ => low_zero
      add_mem' := fun hs ht x hx => (hs x hx).add (ht x hx)
      smul_mem' := fun c _ hs x hx => (hs x hx).smul c }
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ m ≥ n, V n = V m :=
    IsArtinian.monotone_stabilizes ⟨V,fun _ _ h _ hs x hx => (hs x hx).mono (by exact_mod_cast h)⟩
  refine ⟨n,fun s hs hv => ?_⟩
  ext x : 1
  by_contra hx
  obtain ⟨y,hy,hyu⟩ := h x
  obtain ⟨k,hk⟩ := (Frame.step ⟨hs _,hx⟩).live.component (fun z => (hs z).mero) hy
  let m := max n (k+1).toNat
  have hv' : (⟨s,hs⟩ : L.globals) ∈ V m := by
    rw [← hn m (le_max_left ..)]
    exact hv
  exact hk.not_low ((hv' _ hyu).mono (by unfold m; omega))

variable {P : Finset S}

/-- Allowing high poles kills H¹. -/
lemma high_add (L : Line S) (D : Divs S) (hp : Hits (P : Set S)) :
    ∃ n : ℕ, (L.twist (D + stake P n)).Clear := by
  obtain ⟨n,hn⟩ := (L.dual.twist (-D)).hits_kill hp
  refine ⟨n,(L.duality.twist _).clear ?_⟩
  intro s hs
  let M := L.dual.twist (-D)
  have hl (x : S) : M.Low s x (stake P n x) := by
    apply twist_low.mpr
    simpa [add_comm] using twist_safe.mp (hs x).safe
  have ht (x : S) : M.Safe s x := by
    apply (hl x).mono
    by_cases hx : x ∈ P
    · rw [stake_in hx]; positivity
    · exact (stake_out hx).ge
  have he : M.mend s = 0 := by
    apply hn _ (fun x => (ht x).mend)
    intro x (hx : x ∈ P)
    simpa [stake_in hx] using (hl x).congr (ht x).mero.mend_eq.symm
  ext x : 1
  apply (hs x).point_eq regular_zero
  rw [← he]
  exact (ht x).mero.mend_eq.symm

lemma high (L : Line S) (hp : Hits (P : Set S)) :
    ∃ n : ℕ, (L.twist (stake P n)).Clear := by simpa using L.high_add 0 hp

lemma Clear.pegs (hc : L.Clear) (P : Finset S) :
    ∃ s, (∀ x ∈ P, L.Step s x (-1)) ∧ ∀ x ∉ P, L.Regular s x := by
  classical
  have pole (x) := step_polar (chart x) (L.here x) 0
  choose s hs using fun x => hc.solve (pole x).mero.punct
  refine ⟨∑ x ∈ P, s x,fun x hx => ?_,fun x hx =>
    regular_sum (fun y hy => (hs y).2 x (ne_of_mem_of_not_mem hy hx).symm)⟩
  apply ((hs x).step (pole x) (by decide)).near
  rw [← Finset.sum_erase_eq_sub hx]
  exact (regular_sum (fun y hy => (hs y).2 x (Finset.mem_erase.mp hy).1.symm)).safe

/-- A meromorphic section with genuine poles in every component. -/
lemma spikes (L : Line S) (hp : Hits (P : Set S)) :
    ∃ s, (∀ x, L.TrueAt s x) ∧ (∀ x ∈ P, ¬ L.Safe s x) ∧ ∀ x ∉ P, L.Regular s x := by
  classical
  obtain ⟨n,hc⟩ := L.high hp
  obtain ⟨s,hs,hr⟩ := hc.pegs P
  have hf x (hx : x ∈ P) : L.Step s x (-1-n) := by simpa [stake_in hx] using twist_step.mp (hs x hx)
  have hg x (hx : x ∉ P) := (twist_reg (stake_out hx)).mp (hr x hx)
  have hm x : L.Mero s x := if h : x ∈ P then (hf x h).mero else (hg x h).mero
  refine ⟨s,fun x => ?_,fun x hx e => by have := (hf x hx).ge e; omega,hg⟩
  obtain ⟨y,hy,hyp⟩ := hp x
  exact (hf y hyp).live.component hm ((connectedComponent_eq hy) ▸ mem_connectedComponent)

/-- Prescribe a local order; arbitrary poles allowed on P. -/
lemma needle (L : Line S) (hp : Hits (P : Set S)) (hx : x ∉ P) (k : ℤ) :
    ∃ s, L.Step s x k ∧ (∀ y, L.Mero s y) ∧
      ∀ y ∉ P, y ≠ x → L.Regular s y := by
  obtain ⟨n,hc⟩ := L.high_add (Finsupp.single x (-1-k)) hp
  obtain ⟨s,hs,hr⟩ := hc.pegs {x}
  have h : L.Step s x k := by simpa [stake_out hx] using twist_step.mp (hs x (by simp))
  refine ⟨s,h,fun y => ?_,fun y hy hn => ?_⟩
  · obtain rfl|hn := eq_or_ne y x
    · exact h.mero
    · exact twist_mero.mp (hr y (by simpa)).mero
  · exact (twist_reg (by simp [hn,stake_out hy])).mp (hr y (by simpa))

omit [CompactSpace S] in
lemma Step.coord (hf : (bare S).Step f x 1) (hh : HolAt f x) : Coord f x := by
  refine coord_iff.mpr ⟨hh,fun hz => hf.coeff_ne (chart x) bare_frame ?_⟩
  refine ((bare_reg.mpr hh).cf_nat (chart x) bare_frame 1).trans ?_
  simp [(chart x).deriv_eq hh,hz]

omit [CompactSpace S] in
lemma Step.mend_coord (hf : (bare S).Step f x 1) :
    Coord ((bare S).mend f) x ∧ (bare S).mend f x = 0 :=
  have hr := (hf.low.mono (show (0:ℤ) ≤ 1 by decide)).mend
  have h := hf.congr hf.mero.mend_eq.symm
  ⟨h.coord (bare_reg.mp hr),hr.one.mp h.low⟩

lemma needle_coord (hp : Hits (P : Set S)) (hx : x ∉ P) :
    ∃ f, Coord f x ∧ (∀ y, (bare S).Mero f y) ∧ ∀ y ∉ P, HolAt f y := by
  obtain ⟨f,h,hm,hr⟩ := (bare S).needle hp hx 1
  refine ⟨_,h.mend_coord.1,fun y => (hm y).congr (hm y).mend_eq.symm,fun y hy => ?_⟩
  obtain rfl|hn := eq_or_ne y x
  · exact h.mend_coord.1.1
  · exact bare_reg.mp (hr y hy hn).safe.mend

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
