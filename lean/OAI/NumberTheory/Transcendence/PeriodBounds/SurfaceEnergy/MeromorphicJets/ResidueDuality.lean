module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DivisorTwist
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.DualSections
public import Mathlib.Geometry.Manifold.Complex

/-!
# Global residue theorem; duality

We bootstrap from reciprocity in the Bell pairing. Key idea:
there's *some* line with an obstruction not vanishing at a given point;
then write any meromorphic differential form, on that component,
as its obstruction differential times a meromorphic section.
No Stokes needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

namespace Line

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}
variable {a b : S → ℂ} {c : Tile S}

lemma Solves.mero_here (hs : L.Solves x f s) (hf : L.Mero f x) : L.Mero s x := by
  simpa using hs.1.mero.add hf

lemma Solves.mero (hs : L.Solves x f s) (hf : L.Mero f x) (y : S) : L.Mero s y := by
  obtain rfl|hn := eq_or_ne y x
  · exact hs.mero_here hf
  · exact (hs.2 y hn).mero

lemma Solves.step (hs : L.Solves x f s) {i : ℤ} (hf : L.Step f x i) (hi : i < 0) :
    L.Step s x i :=
  hf.near (hs.1.safe.mono (by omega))

variable [CompactSpace S]

open scoped Manifold in
lemma bare_constant (hf : ∀ x, (bare S).Regular f x) : IsLocallyConstant f :=
  MDifferentiable.isLocallyConstant (I := 𝓘(ℂ)) fun x =>
    (bare_reg.mp (hf x)).mdifferentiableAt (by simp)

lemma bare_zero (hf : ∀ x, (bare S).Safe f x) (h : (bare S).Low f x 1) :
    f =ᶠ[𝓝[≠] x] 0 := by
  have hm := (hf x).mero.mend_eq
  have hz := (hf x).mend.one.mp (h.congr hm.symm)
  have hc := bare_constant (fun y => (hf y).mend)
  exact hm.symm.trans (((hc.eventually_eq x).filter_mono nhdsWithin_le_nhds).mono
    fun _ hy => hy.trans hz)

/-- A Bell differential nonzero at x. -/
lemma exists_tau (x : S) : ∃ (L : Line S) (b : L.Bell), b.tau x ≠ 0 := by
  classical
  let D : Divs S := Finsupp.single x (-2)
  let L := (bare S).twist D
  have he := L.here x
  have hh := chart x
  let p := polarMono (ch x) (L.basis x) x 0
  have hp : L.Step p x (-1) := step_polar hh he 0
  have hn : ¬ ∃ s, L.Solves x p s := by
    rintro ⟨s,hs⟩
    have hv : (bare S).Step s x 1 := by
      have := twist_step.mp (hs.step hp (by decide))
      simpa [D] using this
    refine hv.live.ne (bare_zero ?_ hv.low)
    intro y
    obtain rfl|hne := eq_or_ne y x
    · exact hv.low.mono (by decide)
    · exact ((twist_reg (by simp [D,hne])).mp (hs.2 y hne)).safe
  obtain ⟨b,hb⟩ := unsolved hp.mero.punct hn
  exact ⟨_,b,mul_ne_zero (div_ne_zero hh.dh_ne he.2) hb⟩

lemma Bell.sum (b : L.Bell) {d : Finset S} (hs : ∀ x, L.Mero s x)
    (hz : ∀ x ∉ d, b.atPt x s = 0) :
    ∑ x ∈ d, b.atPt x s = 0 := by
  classical
  let n := (finite_bad hs).toFinset
  rw [Finset.sum_subset (s₂ := d ∪ n) Finset.subset_union_left (fun x _ => hz x)]
  exact b.sum_zero (by simp [n])

/-- Sum of residues in *arbitrarily* chosen local coordinates. -/
lemma residue_sum {d : Finset S} (hf : ∀ x, (K S).Mero f x)
    {v : S → S → ℂ} (hv : ∀ x, Coord (v x) x)
    (hz : ∀ x ∉ d, res (v x) x f = 0) :
    ∑ x ∈ d, res (v x) x f = 0 := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := connectedComponent) (t := d.image connectedComponent)
    (fun _ hx => Finset.mem_image_of_mem _ hx)]
  apply Finset.sum_eq_zero
  intro _ hu
  obtain ⟨x,-,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨L,b,hb⟩ := exists_tau x
  let U := connectedComponent x
  have hU : IsClopen U :=
    letI := ChartedSpace.locallyConnectedSpace ℂ S
    isClopen_connectedComponent
  have hb' := b.tau_reg L.duality
  let s := U.indicator (f / b.tau)
  have hyes {y : S} (hy : y ∈ U) : s =ᶠ[𝓝 y] f / b.tau :=
    (hU.isOpen.eventually_mem hy).mono fun _ hz => indicator_of_mem hz _
  have hno {y : S} (hy : y ∉ U) : s =ᶠ[𝓝 y] 0 :=
    (hU.compl.isOpen.eventually_mem hy).mono fun _ hz => indicator_of_notMem hz _
  have hs (y) : L.Mero s y := by
    by_cases hy : y ∈ U
    · exact ((L.duality.mix y).flip.div_mero (hf y) (hb' y).mero).congr
        ((hyes hy).symm.filter_mono nhdsWithin_le_nhds)
    · exact (regular_zero.congr (hno hy).symm).mero
  have eq (y) : b.atPt y s = if connectedComponent y = connectedComponent x
      then res (v y) y f else 0 := by
    by_cases hy : y ∈ U
    · rw [ite_eq_left (connectedComponent_eq hy).symm, b.residue (hv y) (hs y)]
      have h := (Frame.step ⟨hb' x,hb⟩).live.component (fun z => (hb' z).mero) hy
      apply cf_congr (hv y)
      filter_upwards [(hyes hy).filter_mono nhdsWithin_le_nhds, h.ev_ne] with z hz hn
      rw [Pi.mul_apply,hz,Pi.div_apply,div_mul_cancel₀ _ hn]
    · rw [ite_eq_right (show connectedComponent y ≠ connectedComponent x from
        fun he => hy (show y ∈ connectedComponent x from he ▸ mem_connectedComponent))]
      exact b.zero_of_regular (regular_zero.congr (hno hy).symm)
  rw [Finset.sum_filter]
  simp_rw [← eq]
  exact b.sum hs (fun y hy => by simp [eq,hz y hy])

lemma residue_one (hf : ∀ y, (K S).Mero f y) (hh : Coord h x)
    (hz : ∀ y, y ≠ x → (K S).Safe f y) : res h x f = 0 := by
  classical
  let v y := if y = x then h else ch y
  have hv (y) : Coord (v y) y := by unfold v; split; subst y; exact hh; exact chart _
  simpa [v] using residue_sum (d := {x}) hf hv (fun y hy => (hz y (by simpa using hy)).res (hv y))

lemma residue_two {y : S} (hne : x ≠ y)
    (hf : ∀ z, (K S).Mero f z) (hh : Coord h x) (hg : Coord g y)
    (hz : ∀ z, z ≠ x → z ≠ y → (K S).Safe f z) :
    res h x f + res g y f = 0 := by
  classical
  let v z := if z = x then h else if z = y then g else ch z
  have hv (z) : Coord (v z) z := by
    unfold v
    split
    · subst z; exact hh
    split
    · subst z; exact hg
    exact chart _
  simpa [v,hne,hne.symm] using residue_sum (d := {x,y}) hf hv
    (fun z hz' => (hz z (by aesop) (by aesop)).res (hv z))

omit [CompactSpace S] in
lemma Dual.product (d : L.Dual M) (hs : ∀ x, L.Mero s x) (ht : ∀ x, M.Mero t x) (x : S) :
    (K S).Mero (s * t) x := (d.mix x).mero (hs x) (ht x)

/-- If one can solve a pole, the corresponding dual coefficient vanishes. -/
lemma Dual.annihilation (d : L.Dual M) (hh : Coord h x) (he : L.Frame e x)
    {l : ℕ} (hs : L.Solves x (polarMono h e x l) s) (ht : ∀ y, M.Regular t y) :
    cf h x (dh h / e) l t = 0 := by
  have hp := d.product (hs.mero (step_polar hh he l).mero) (fun y => (ht y).mero)
  rw [← d.res_polar hh he (ht x).mero l, ← sub_sub_cancel s (polarMono h e x l), sub_mul, map_sub,
    d.res_safe hh hs.1.safe (ht x).safe, sub_zero]
  exact residue_one hp hh (fun y hy => (d.mix y).low (hs.2 y hy).safe (ht y).safe)

lemma Dual.clear_iff (d : L.Dual M) : L.Clear ↔ M.NoGlobalSections := by
  refine ⟨fun h t ht => ?_, d.clear⟩
  ext x : 1
  have hh := chart x
  have he := L.here x
  have hb := d _ _ _ he hh
  obtain ⟨_,hs⟩ := h.solve (step_polar hh he 0).mero.punct
  have ha := d.annihilation hh he hs ht
  simpa [(ht x).value hh hb,hh.dh_ne,he.2] using ha

lemma Dual.h1 (d : L.Dual M) : L.HOneVanishes ↔ M.NoGlobalSections := by
  rw [← d.clear_iff]; exact ⟨HOneVanishes.clear,Clear.h1⟩

lemma Dual.acyclic (d : L.Dual M) (h : L.Acyclic) : M.Acyclic :=
  ⟨d.h1.mp h.h1,d.symm.h1.mpr h.h0⟩

omit [CompactSpace S] in
lemma Acyclic.clear (h : L.Acyclic) : L.Clear := h.h1.clear

/-- Čech vanishing follows already from pole extension at one point. -/
lemma h1_of_solves [PreconnectedSpace S] (hh : Coord h x) (he : L.Frame e x)
    (sol : ∀ l, ∃ s, L.Solves x (polarMono h e x l) s) :
    L.HOneVanishes := by
  apply L.duality.h1.mpr
  intro t ht
  have hloc := locally_true (fun y => (ht y).mero)
  ext y : 1
  by_contra hn
  have ht' : L.dual.TrueAt t x := by
    rw [hloc.apply_eq_of_preconnectedSpace x y]
    exact (Frame.step ⟨ht y, hn⟩).live
  obtain ⟨k,hk⟩ := ht'
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (hk.ge (ht x).safe)
  obtain ⟨_,hs⟩ := sol n
  exact hk.coeff_ne hh (he.dual hh) (L.duality.annihilation hh he hs ht)

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
