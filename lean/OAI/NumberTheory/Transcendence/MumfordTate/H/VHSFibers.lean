module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSSpec
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSCorner
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Lefschetz.SNCChart

/-!
# Finite fibers via corner isolation
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Function Filter Topology Set Analytic CategoryTheory AlgebraicGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Plots X] [Plots Y]
  {obs : X → Set (Fil V)} {A : Set X}

omit [FiniteDimensional ℂ V] in
public theorem Model.Variation.comp (hv : M.Variation obs A) (f : Y → X)
    (hf : ∀ y, HolIsoAt f y) :
    M.Variation (obs ∘ f) (f ⁻¹' A) :=
  fun p x hp => hv _ _ ((hf (p x)).comp hp)

def BoundaryCharts (j : X → Y) : Prop :=
  ∀ y, ∃ (n : ℕ) (p : Cn n → Y) (s : Set (Fin n)),
    HolIsoAt p 0 ∧ p 0 = y ∧
    ∀ᶠ z in 𝓝 0, p z ∈ range j ↔ ∀ i ∈ s, z i ≠ 0

theorem of_boundary [CompactSpace Y] (j : X → Y)
    (hj : ∀ x, HolIsoAt j x) (hi : Injective j) (hc : BoundaryCharts j)
    (hv : M.Variation obs A) (β : Fil V) :
    {x ∈ A | β ∈ obs x}.Finite := by
  rcases isEmpty_or_nonempty X with h|h
  · exact Set.toFinite _
  obtain ⟨r, hr⟩ := hi.hasLeftInverse
  have rg {y} (hy : y ∈ range j) : HolIsoAt r y := by
    obtain ⟨x, rfl⟩ := hy
    exact (hj x).symm (Eventually.of_forall hr)
  have loc (y) : ∀ᶠ w in 𝓝 y, ∀ x ∈ {x ∈ A | β ∈ obs x}, j x = w → w = y := by
    obtain ⟨n,p,s,hp,rfl,hs⟩ := hc y
    have hpv : ∀ᶠ z in 𝓝 0, (∀ i ∈ s, z i ≠ 0) →
        M.VarAt (obs ∘ (r ∘ p)) z (r (p z) ∈ A) := by
      filter_upwards [hp.eventually, hs] with z hz hz' hn
      exact hv _ _ ((rg (hz'.mpr hn)).comp hz)
    rw [← hp.map_nhds_eq, eventually_map]
    filter_upwards [Corner.isolation s (a := fun z => r (p z) ∈ A) hpv β, hs] with z iso hs'
    intro x hx e
    apply congrArg p (iso (hs'.mp ⟨x,e⟩) ?_ ?_)
    · rw [← e, hr]; exact hx.1
    · simpa [← e, hr _] using hx.2
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover _ (fun y _ => loc y)
  refine t.finite_toSet.of_injOn (f := j) (fun x hx => ?_) hi.injOn
  obtain ⟨y,hy,e⟩ := mem_iUnion₂.mp (ht (mem_univ (j x)))
  rw [e x hx rfl]
  exact hy

end

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}

theorem charts (P : Resolution.Model π) (s : (Sp k).pt ℂ) :
    BoundaryCharts (P.j.an (s := s) P.over) := by
  classical
  intro y
  obtain ⟨n, e, hy, he⟩ := (P.snc.sncAt y.val.support).exists_anChart (x := y)
  let I := Scheme.Hom.active y.val.support P.V
  let l := Fintype.equivFin (I ⊕ Fin n)
  let m := Fintype.card (I ⊕ Fin n)
  let L : Cn m ≃L[ℂ] (I → ℂ) × Cn n :=
    ((LinearEquiv.funCongrLeft ℂ ℂ l).trans
      (LinearEquiv.sumArrowLequivProdArrow ..)).toContinuousLinearEquiv
  have ey (i : I) : (e y).1 i = 0 := ((he y hy i).mp i.2).choose_spec
  let q (z : Cn m) := L z + e y
  have q0 : q 0 = e y := by simp [q]
  have hq : HolIsoAt q 0 :=
    ⟨holAt_iff.mpr ((L.analyticAt _).add analyticAt_const),
      fun v => L.symm (v - e y),
      holAt_iff.mpr ((L.symm.analyticAt _).comp (analyticAt_id.sub analyticAt_const)),
      Eventually.of_forall (by simp [q]),
      Eventually.of_forall (by simp [q])⟩
  have tgt : q 0 ∈ e.target := q0.symm ▸ e.map_source hy
  refine ⟨m, e.symm ∘ q, range (fun i : I => l (.inl i)), (e.symm.holIsoAt tgt).comp hq,
    by rw [Function.comp_apply, q0, e.left_inv hy], ?_⟩
  filter_upwards [hq.holAt.continuousAt (e.open_target.mem_nhds tgt)] with z hz
  rw [P.j.range_an_support, mem_preimage, P.range, forall_mem_range]
  have coord (i : I) : (e (e.symm (q z))).1 i = z (l (.inl i)) := by
    rw [e.right_inv hz]
    change _ + (e y).1 i = _
    rw [ey, add_zero]
    rfl
  have test := he _ (e.map_target hz)
  constructor
  · intro h i h0
    exact h i ((test i).mpr ⟨i.2, (coord i).trans h0⟩)
  · intro h i hi
    obtain ⟨hi', hz⟩ := (test i).mp hi
    exact h ⟨i,hi'⟩ ((coord _).symm.trans hz)

variable [CharZero k]

theorem finite_affine [Resolution] [IsAffine X] [Smooth π] {s : (Sp k).pt ℂ}
    {obs : π.An s → Set (Fil V)} {A : Set (π.An s)}
    (hv : M.Variation obs A) (β : Fil V) :
    {x ∈ A | β ∈ obs x}.Finite := by
  obtain ⟨P, hP, -⟩ := Resolution.compactifyAffine π inferInstance
  have := IsProjective.isProper P.π
  exact of_boundary _ (P.j.holIsoAt_an P.over)
    (P.j.isOpenEmbedding_an P.over).injective (charts P s) hv β

public theorem FiniteFibers.assemblyStep.{u} [Resolution] : FiniteFibers.{u} := by
  intro k _ _ X π _ _ s V _ _ _ M obs A hv β
  have := QuasiCompact.compactSpace_of_compactSpace π
  let c := X.affineCover.finiteSubcover
  let j := fun i => (c.f i).an (s := s) (π' := π) rfl
  have h (i) := (finite_affine
    (hv.comp (j i) ((c.f i).holIsoAt_an _)) β).image (j i)
  refine (Set.finite_iUnion h).subset (fun x hx => ?_)
  obtain ⟨i, hx'⟩ : ∃ i, x ∈ range (j i) := by
    use c.idx x.val.support
    unfold j
    rw [Scheme.Hom.range_an_support]
    exact c.covers x.val.support
  obtain ⟨y,rfl⟩ := hx'
  exact mem_iUnion.mpr ⟨i,y,hx,rfl⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
