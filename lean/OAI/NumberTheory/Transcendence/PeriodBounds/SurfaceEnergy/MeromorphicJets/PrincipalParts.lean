module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ClosedRange
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.GraphEvaluation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Principal parts and obstruction functionals

We include an algebraic extension trick: a Test (∂̄ obstruction)
induces a functional on singularity data, extended linearly to
*all* prescriptions (families of germs of arbitrary functions).
The trick simplifies algebra of the local residue pairings.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line

variable [IsSurface S] [CompactSpace S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

variable {p : (S → ℂ) →ₗ[ℂ] ℂ}

/-- An obstruction functional also on principal parts. -/
structure Bell (L : Line S) where
  test : (S → ℂ) →ₗ[ℂ] ℂ
  spec : L.Test test
  peal : (S → S → ℂ) →ₗ[ℂ] ℂ
  eq (r : S → S → ℂ) (a s : S → ℂ) (hs : ∀ x, L.Draw (s - r x) a x) : peal r = test a

private def pairs (L : Line S) : Submodule ℂ ((S → S → ℂ) × (S → ℂ)) where
  carrier := {z | ∃ s, ∀ x, L.Draw (s - z.1 x) z.2 x}
  zero_mem' := ⟨0,fun _ => by simpa using draw_zero⟩
  add_mem' := fun ⟨s,h⟩ ⟨t,k⟩ => ⟨s + t, fun x => by
    rw [Prod.fst_add, Pi.add_apply, add_sub_add_comm]; exact (h x).add (k x)⟩
  smul_mem' := fun c _ ⟨s,h⟩ => ⟨c • s, fun x => by
    rw [Prod.smul_fst, Pi.smul_apply, ← smul_sub]; exact (h x).smul _⟩

lemma Test.bell (hp : L.Test p) : ∃ b : L.Bell, b.test = p := by
  let proj := (LinearMap.fst ℂ _ _).comp (pairs L).subtype
  let rhs := (LinearMap.snd ℂ _ _).comp (pairs L).subtype
  have h : p.comp rhs ∈ LinearMap.range proj.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨⟨r,a⟩,s,hs⟩ hr
    change r = 0 at hr
    subst r
    exact hp.kill (mem_image.mpr ⟨s,fun x => by simpa using! hs x⟩)
  obtain ⟨q,hq⟩ := h
  exact ⟨⟨p,hp,q,fun r a s hs => LinearMap.congr_fun hq ⟨(r,a),s,hs⟩⟩,rfl⟩

lemma separate_bell (ha : ∀ x, L.Clean a x) (hne : a ∉ L.image) :
    ∃ b : L.Bell, b.test a ≠ 0 := by
  obtain ⟨p,hp,hne⟩ := separate ha hne
  obtain ⟨b,rfl⟩ := hp.bell
  exact ⟨b,hne⟩

/-! ## Functionals on germs -/

namespace Bell

open Classical in
/-- Peal on a single prescription. -/
def atPt (b : L.Bell) (x : S) : (S → ℂ) →ₗ[ℂ] ℂ :=
  b.peal.comp (LinearMap.single ℂ (fun _ => S → ℂ) x)

lemma peal_zero (b : L.Bell) {r : S → S → ℂ}
    (hs : ∀ x, L.Regular (s - r x) x) : b.peal r = 0 := by
  rw [b.eq r 0 s (fun x => (hs x).draw), map_zero]

lemma single_eq (b : L.Bell)
    (h : L.Draw (s - f) a x) (hs : ∀ y, y ≠ x → L.Draw s a y) :
    b.atPt x f = b.test a := by
  classical
  refine b.eq (Pi.single x f) a s ?_
  intro y
  by_cases hy : y = x
  · simpa [hy] using h
  · simpa [hy] using hs y hy

lemma single_zero (b : L.Bell) (h : L.Solves x f s) : b.atPt x f = 0 := by
  rw [b.single_eq h.1.draw (fun y hy => (h.2 y hy).draw), map_zero]

lemma zero_of_regular (b : L.Bell) (h : L.Regular f x) : b.atPt x f = 0 :=
  b.single_zero ⟨regular_zero.sub h,fun _ _ => regular_zero⟩

lemma zero_of_punct (b : L.Bell) (h : f =ᶠ[𝓝[≠] x] 0) : b.atPt x f = 0 := by
  classical
  apply b.single_zero (s := Pi.single x (f x))
  constructor
  · refine regular_zero.congr (EventuallyEq.symm (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ?_))
    · filter_upwards [h, self_mem_nhdsWithin] with y hy hn
      change y ≠ x at hn
      simp [hy, hn]
    · simp
  · intro y hy
    refine regular_zero.congr ?_
    filter_upwards [eventually_ne_nhds hy] with z hz
    simp [hz]

lemma punct_eq (b : L.Bell) (h : f =ᶠ[𝓝[≠] x] g) : b.atPt x f = b.atPt x g := by
  rw [← sub_eq_zero, ← map_sub]
  exact b.zero_of_punct (h.mono fun _ hy => sub_eq_zero.mpr hy)

/-- Reciprocity. -/
lemma sum_zero (b : L.Bell) {d : Finset S} (hf : ∀ x ∉ d, L.Regular f x) :
    ∑ x ∈ d, b.atPt x f = 0 := by
  classical
  change ∑ x ∈ d, b.peal (Pi.single x f) = 0
  rw [← map_sum]
  refine b.peal_zero (s := f) (fun x => ?_)
  rw [Finset.sum_apply]
  simp_rw [Pi.single_apply]
  by_cases hx : x ∈ d
  · simpa [hx] using (regular_zero (x := x) (L := L))
  · simpa [hx] using (hf x hx)

end Bell

/-! ## Single principal parts -/

/-- Extension problem with ∂̄ and one prescribed singularity. -/
structure Sings (L : Line S) (x : S) (f s a : S → ℂ) : Prop where
  here : L.Draw (s - f) a x
  away (y : S) (hy : y ≠ x) : L.Draw s a y

section
omit [CompactSpace S]

lemma sings_zero : L.Sings x f s 0 ↔ L.Solves x f s :=
  ⟨fun h => ⟨h.here.regular,fun y hy => (h.away y hy).regular⟩,
   fun h => ⟨h.1.draw,fun y hy => (h.2 y hy).draw⟩⟩

open Classical in
lemma Sings.clean (h : L.Sings x f s a) (y : S) : L.Clean a y :=
  if hy : y = x then hy.symm ▸ h.here.clean else (h.away y hy).clean

lemma Sings.correct (h : L.Sings x f s a) (ht : ∀ y, L.Draw t a y) :
    L.Solves x f (s - t) :=
  ⟨by rw [sub_right_comm]; exact h.here.diff (ht _),
    fun y hy => (h.away y hy).diff (ht _)⟩

lemma barr_ev_zero (hh : HolAt h x) : barr h =ᶠ[𝓝 x] 0 :=
  (hol_ev hh).mono fun _ => barr_zero

lemma sings_cut {u : Set S} {r : S → ℂ} (cr : Cut u r) (ho : r =ᶠ[𝓝 x] 1)
    (hf : ∀ y ∈ u, y ≠ x → L.Regular f y) :
    L.Sings x f (r * f) (barr r * f) := by
  constructor
  · refine draw_zero.congr (ho.mono fun _ hy => by simp [hy]) ?_
    exact (barr_ev_zero (hol_congr hol_const ho.symm)).mono fun _ hy => by simp [hy]
  · intro y hy
    by_cases h : y ∈ u
    · exact (hf y h hy).color (Eventually.of_forall cr.soft)
    · have hz := cr.off h
      refine draw_zero.congr (hz.mono fun _ hz => by simp [hz]) ?_
      exact (barr_ev_zero (hol_congr hol_const hz.symm)).mono fun _ hz => by simp [hz]

end

lemma exists_sings (hf : ∀ᶠ y in 𝓝[≠] x, L.Regular f y) :
    ∃ s a, L.Sings x f s a := by
  obtain ⟨u,hu,ho,hx⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  obtain ⟨r,cr,hr⟩ := cutoff isClosed_singleton ho (singleton_subset_iff.mpr hx)
  exact ⟨_,_,sings_cut cr (hr x rfl) (fun _ hy => hu hy)⟩

lemma Clear.solve (hc : L.Clear) (hf : ∀ᶠ y in 𝓝[≠] x, L.Regular f y) :
    ∃ s, L.Solves x f s := by
  obtain ⟨_,a,h⟩ := exists_sings hf
  obtain ⟨t,ht⟩ := hc a h.clean
  exact ⟨_, h.correct ht⟩

lemma Clear.part (hc : L.Clear) (hf : ∀ᶠ y in 𝓝[≠] x, L.Regular f y) :
    L.Solves x f (L.part x f) :=
  Classical.epsilon_spec (hc.solve hf)

lemma unsolved (hf : ∀ᶠ y in 𝓝[≠] x, L.Regular f y) (hn : ¬ ∃ s, L.Solves x f s) :
    ∃ b : L.Bell, b.atPt x f ≠ 0 := by
  obtain ⟨_,a,h⟩ := exists_sings hf
  obtain ⟨b,hb⟩ := separate_bell h.clean (fun ⟨_,ht⟩ => hn ⟨_,h.correct ht⟩)
  exact ⟨b,by rwa [b.single_eq h.here h.away]⟩

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
