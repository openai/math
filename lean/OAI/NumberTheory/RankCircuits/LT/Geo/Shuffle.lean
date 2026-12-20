module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Fog
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

/-- An equivariant projection on an invariant open set. -/
structure Eye (i : L →* H) where
  dom : Set H
  q : H → L
  op : IsOpen dom
  cont : ContinuousOn q dom
  stable : ∀ t g, g ∈ dom → i t * g ∈ dom
  q_mul : ∀ t g, g ∈ dom → q (i t * g) = t * q g

namespace Eye

variable {i : L →* H} (e : Eye i)

theorem mem (t : L) (g : H) : i t * g ∈ e.dom ↔ g ∈ e.dom :=
  ⟨fun h => by simpa using e.stable t⁻¹ _ h, e.stable t g⟩

open Classical in
private def Q (g : H) : L := if g ∈ e.dom then e.q g else 1

private def swap (x : L × H) : L × H :=
  let t := x.1 * (e.Q x.2)⁻¹
  let y := i t * x.2
  (t⁻¹ * e.Q y, y)

private theorem swap_mem (x) : (e.swap x).2 ∈ e.dom ↔ x.2 ∈ e.dom := e.mem _ _

private theorem swap_swap (x) : e.swap (e.swap x) = x := by
  simp [swap, mul_assoc]

private theorem swap_on (z : L) {g : H} (hg : g ∈ e.dom) :
    e.swap (z,g) = (e.q g, i (z * (e.q g)⁻¹) * g) := by
  dsimp [swap,Q]
  rw [ite_eq_left hg, ite_eq_left (e.stable _ _ hg), e.q_mul _ _ hg, inv_mul_cancel_left]

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
    [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

variable (ci : Continuous i) (ν : Measure L) [ν.IsHaarMeasure]
    (μ : Measure H) [μ.IsHaarMeasure]
include ci

omit [T2Space H] in
private theorem swap_preserving : MeasurePreserving e.swap (ν.prod μ) (ν.prod μ) := by
  classical
  have m : Measurable e.Q :=
    e.cont.measurable_piecewise (continuousOn_const (c := 1)) e.op.measurableSet
  have a := (MeasurePreserving.id μ).skew_product (μc := ν) (μd := ν)
    (g := fun g z => z * (e.Q g)⁻¹)
    (measurable_snd.mul (m.comp measurable_fst).inv)
    (Eventually.of_forall fun _ => (measurePreserving_mul_right _ _).map_eq)
  have b := (ν.measurePreserving_inv).skew_product (μc := μ) (μd := μ)
    (g := fun t g => i t * g)
    ((ci.measurable.comp measurable_fst).mul measurable_snd)
    (Eventually.of_forall fun _ => (measurePreserving_mul_left _ _).map_eq)
  have c := (MeasurePreserving.id μ).skew_product (μc := ν) (μd := ν)
    (g := fun g z => z * e.Q g)
    (measurable_snd.mul (m.comp measurable_fst))
    (Eventually.of_forall fun _ => (measurePreserving_mul_right _ _).map_eq)
  have swap := Measure.measurePreserving_swap (μ := ν) (ν := μ)
  have swap' := Measure.measurePreserving_swap (μ := μ) (ν := ν)
  exact (swap'.comp (c.comp swap)).comp (b.comp (swap'.comp (a.comp swap)))

theorem distribute (w : C_c(L, ℂ)) (ψ : C_c(H, ℂ)) (hs : tsupport ψ ⊆ e.dom) :
    ∃ (D : C_c(L, ℂ)) (b : C_c(H, ℂ)), tsupport D ⊆ e.q '' tsupport ψ ∧
      D 1 = (∫ g, b g ∂μ) ∧
      (∀ g, b g = w (e.q g) * ψ (i (e.q g)⁻¹ * g)) ∧
      (∀ p : L → ℂ, Continuous p →
        (∫ z, D z * p z ∂ν) = (∫ z, w z ∂ν) * ∫ g, ψ g * p (e.q g) ∂μ) := by
  let S : Set (L × H) := Prod.snd ⁻¹' e.dom
  let K := tsupport w ×ˢ tsupport ψ
  have cont : ContinuousOn e.swap S := by
    have c := e.cont.comp (continuous_snd.continuousOn (s := S)) fun _ h => h
    refine ContinuousOn.congr (f := fun x => (e.q x.2, i (x.1 * (e.q x.2)⁻¹) * x.2)) ?_
      (fun x hx => e.swap_on _ hx)
    exact c.prodMk ((ci.comp_continuousOn (continuousOn_fst.mul c.inv)).mul continuousOn_snd)
  have sub : K ⊆ S := fun _ h => hs h.2
  have ck : IsCompact (e.swap '' K) :=
    (w.hasCompactSupport.isCompact.prod ψ.hasCompactSupport.isCompact).image_of_continuousOn
      (cont.mono sub)
  have sub' : e.swap '' K ⊆ S := image_subset_iff.mpr fun x h => (e.swap_mem x).mpr (sub h)
  have mem (x) (h : w (e.swap x).1 * ψ (e.swap x).2 ≠ 0) : x ∈ e.swap '' K :=
    ⟨e.swap x, ⟨subset_tsupport _ (left_ne_zero_of_mul h),
      subset_tsupport _ (right_ne_zero_of_mul h)⟩, e.swap_swap x⟩
  obtain ⟨B,be,bs⟩ := Fog.extend (e.op.preimage continuous_snd)
    ((w.continuous.comp_continuousOn cont.fst).mul (ψ.continuous.comp_continuousOn cont.snd))
    ck sub' (fun x _ => mem x)
  obtain ⟨D,de,ds⟩ := Fog.marginal μ B
  refine ⟨D, Fog.slice B 1, ?_, de 1, ?_, ?_⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := ds hz
    obtain ⟨⟨z,g⟩,h,rfl⟩ := bs hx
    rw [e.swap_on _ (hs h.2)]
    exact mem_image_of_mem _ h.2
  · intro g
    change B (1,g) = _
    by_cases hg : g ∈ e.dom
    · simpa [Function.comp_def, e.swap_on _ hg] using be (show (1,g) ∈ S from hg)
    · have z₁ : B (1,g) = 0 := not_not.mp fun h => hg (sub' (bs (subset_tsupport _ h)))
      have z₂ : ψ (i (e.q g)⁻¹ * g) = 0 := not_not.mp fun h =>
        hg ((e.mem ..).mp (hs (subset_tsupport _ h)))
      rw [z₁,z₂,mul_zero]
  intro p pc
  let F x := B x * p x.1
  have mp := e.swap_preserving ci ν μ
  calc
    _ = ∫ x, F x ∂(ν.prod μ) := by
      rw [integral_prod F (Fog.mul_integrable B (pc.comp continuous_fst))]
      simp [F, integral_mul_const, de]
    _ = ∫ x, F (e.swap x) ∂(ν.prod μ) := by
      nth_rw 1 [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable
        (B.continuous.mul (pc.comp continuous_fst)).aestronglyMeasurable
    _ = _ := by
      rw [← integral_prod_mul]
      congr 1
      funext ⟨z,g⟩
      change B (e.swap (z,g)) * p _ = w z * (ψ g * p (e.q g))
      by_cases hg : g ∈ e.dom
      · rw [be ((e.swap_mem _).mpr hg)]
        change w (e.swap _).1 * ψ (e.swap _).2 * _ = _
        rw [e.swap_swap]
        rw [e.swap_on _ hg,mul_assoc]
      · have z₁ : B (e.swap (z,g)) = 0 := not_not.mp fun h =>
          hg ((e.swap_mem _).mp (sub' (bs (subset_tsupport _ h))))
        have z₂ : ψ g = 0 := not_not.mp fun h => hg (hs (subset_tsupport _ h))
        simp [z₁,z₂]

end Eye

end OAI.NumberTheory.RankCircuits.LT.Geo
