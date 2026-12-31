module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Quiver
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.PanelFace

/-! # Light masks -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory Filter Topology
open scoped Ultra

variable {G : Ground} {X : Space G.k} {F : FieldOver G}
    {A : G.Alg} {x : X A} {s : Set X.Pt}

structure Mask (x : X A) (s : Set X.Pt) where
  eqs : Finset A
  detect (P) : point x P ∈ s ↔ ∀ a ∈ eqs, a ∈ P.asIdeal

namespace Mask
open PrimeSpectrum

lemma exists_mask [ChartDimAPI G.k] (p : Pane X) (hs : IsClosed s) :
    Nonempty (Mask p.x s) := by
  let v := point p.x ⁻¹' s
  have z : IsClosed v := hs.preimage (continuous_point _)
  let I := vanishingIdeal v
  have e : zeroLocus I = v := (zeroLocus_vanishingIdeal_eq_closure _).trans z.closure_eq
  have cover : vᶜ ⊆ ⋃ a : I, (basicOpen a.val : Set (PrimeSpectrum p.A)) := by
    intro P h
    by_contra bad
    apply h
    rw [← e]
    exact fun a ha => not_not.mp (fun l => bad (Set.mem_iUnion.mpr ⟨⟨a,ha⟩,l⟩))
  have := p.noeth
  obtain ⟨u,hu⟩ := (TopologicalSpace.NoetherianSpace.isCompact vᶜ).elim_finite_subcover _
    (fun _ => (basicOpen _).isOpen) cover
  refine ⟨u.map (.subtype _),fun P => ⟨?_,?_⟩⟩

  · intro h a ha
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp ha
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp a.property P h
  · intro h
    by_contra bad
    obtain ⟨a,ha,n⟩ := Set.mem_iUnion₂.mp (hu (show P ∈ vᶜ from bad))
    exact n (h _ (Finset.mem_map.mpr ⟨a,ha,rfl⟩))

def Light (m : Mask x s) (c : ℝ) (f : A ⟶ F.ring) : Prop :=
  ∀ a ∈ m.eqs, ‖(f a : unitBall F.K)‖ ≤ c

def zone (m : Mask x s) (c : ℝ) : Set (X F.ring) :=
  {y | ∃ f, X.map f x = y ∧ m.Light c f}

variable (m : Mask x s) {Z : Set (X F.ring)}

lemma tube [UltraCharted G.k] (hx : Charted X) {c : ℝ} (hc : c < 1) :
    Tube s (m.zone (F := F) c) :=
  Crossbow.tube hx ⟨_,x,m.eqs,fun P h => (m.detect P).mpr (fun _ ha => h ha)⟩ hc

lemma catches (h : Tube s Z) :
    ∀ᶠ c in 𝓝[<] 1, ∀ f, X.map f x ∈ Z → m.Light c f := by
  have : ∀ᶠ c in 𝓝[<] 1, ∀ a : m.eqs, ∀ f, X.map f x ∈ Z → ‖(f a : unitBall F.K)‖ ≤ c := by
    refine eventually_all.mpr fun a => ?_
    obtain ⟨b,hb,n⟩ := h x a (fun P hp => (m.detect _).mp hp a a.property)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)]
      with c hc f t using (n f t).trans hc.le
  filter_upwards [this] with c hc f t a ha using hc ⟨a,ha⟩ f t


variable {I : Type} {U : UFrame I}

lemma seen (T : TwoStage F U) (f : I → (A ⟶ F.ring)) :
    point (X.map (fling U f ≫ crumb T) x) ⊥ ∈ s ↔
      ∃ c < 1, ∀ᶠ i in U.f, m.Light c (f i) := by
  rw [point_map,m.detect]
  constructor
  · intro h
    have : ∀ᶠ c in 𝓝[<] 1, ∀ a : m.eqs, ∀ᶠ i in U.f, ‖(f i a : unitBall F.K)‖ ≤ c := by
      refine eventually_all.mpr fun a => ?_
      obtain ⟨b,hb,n⟩ := (crumb_zero T f a).mp (h a a.property)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)]
        with c hc using n.mono (fun _ h => h.trans hc.le)
    obtain ⟨c,hc,n⟩ := (eventually_mem_nhdsWithin.and this).exists
    exact ⟨c,hc,(eventually_all.mpr n).mono (fun _ h a ha => h ⟨a,ha⟩)⟩
  · rintro ⟨c,hc,n⟩ a ha
    exact (crumb_zero T f a).mpr ⟨c,hc,n.mono (fun _ h => h a ha)⟩

end Mask

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
