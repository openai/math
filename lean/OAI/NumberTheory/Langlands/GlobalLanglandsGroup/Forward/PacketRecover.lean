module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Packet
public import OAI.NumberTheory.Langlands.PiBoxBasic

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Density

/-! Recovering membership of m by testing packets in external products. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open Filter Topology Module

/-- Finite interpolation implies membership in a closed set. -/
theorem mem_of_finite {A B : Type*} [TopologicalSpace B]
    {s : Set (A → B)} (hs : IsClosed s) (f : A → B)
    (h : ∀ t : Finset A, ∃ g ∈ s, ∀ x ∈ t, g x = f x) : f ∈ s := by
  classical
  choose g hg eq using h
  have lim : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ({x} : Finset A)] with t ht
    exact (eq t x (ht (Finset.mem_singleton_self _))).symm
  exact hs.mem_of_tendsto lim (Eventually.of_forall hg)

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {n : ℕ}
  [T2Space G] {m : Axis G n → ℂ}

/-- If all scalar coefficient functions of packets of m, for external
products of irreducibles, lie in a closed (product topology) subspace
then m lies in it. -/
theorem mem_of_packet (p : Submodule ℂ (Axis G n → ℂ))
    (hp : IsClosed (p : Set (Axis G n → ℂ))) (hc : Continuous m)
    (h : ∀ (X : Fin n → FRep ℂ G), (∀ i, (X i).Simple) →
      ∀ (hx : ∀ i, (X i).IsContinuous) (w : FRep.piBox X) (ℓ : Dual ℂ (FRep.piBox X)),
        (fun z ↦ ℓ (act _ z (packet hc (FRep.isContinuous_piBox hx) w) 1)) ∈ p) :
    m ∈ p := by
  let T := LinearMap.pi fun z ↦ avg.toLinearMap.comp (LinearMap.mulLeft ℂ (lefts hc z))
  have hd : Dense (p.comap T : Set C(Fin n → G, ℂ)) := by
    refine dense_piBox.mono (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_))
    rintro b ⟨X,hs,hx,w,ℓ,hb⟩
    change T b ∈ p
    let hr := FRep.isContinuous_piBox hx
    have eq : T b = fun z ↦ ℓ (act _ z (packet hc hr w) 1) := by
      have : b = coefMap hr w ℓ :=
        ContinuousMap.ext fun k ↦ by rw [hb, coefMap_apply]
      funext z
      rw [packet_act, map_one, one_mul, this]
      rfl
    rw [eq]; exact h X hs hx w ℓ
  refine mem_of_finite hp m fun t ↦ ?_
  let V := Submodule.span ℂ (lefts hc '' (t : Set _))
  have : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite _ (t.finite_toSet.image _)
  obtain ⟨b,hb,e⟩ := avg_interpolate V _ hd
  refine ⟨T b,hb, fun x hx ↦ ?_⟩
  change avg (lefts hc x * b) = m x
  rw [e _ (Submodule.subset_span ⟨x,hx,rfl⟩), lefts_apply]
  simp

theorem exists_packet (hc : Continuous m) (hne : m ≠ 0) :
    ∃ X : Fin n → FRep ℂ G, (∀ i, (X i).Simple) ∧
      ∃ (hx : ∀ i, (X i).IsContinuous) (w : FRep.piBox X),
        packet hc (FRep.isContinuous_piBox hx) w ≠ 0 := by
  by_contra! h
  apply hne
  refine Submodule.mem_bot _ |>.mp (mem_of_packet ⊥ ?_ hc ?_)
  · simp
  · intro X hs hx w ℓ
    rw [h X hs hx w, Submodule.mem_bot]
    ext z
    simp

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
