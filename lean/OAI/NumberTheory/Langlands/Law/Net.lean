module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Constructions

/-! # Compactness helpers -/

public section

namespace OAI.NumberTheory.Langlands.Law

open Filter
open scoped Topology

theorem subnet_ci {I : Type} (F : Filter I) [F.NeBot] :
    ∃ (J : Type) (U : UFrame J) (r : J → I), U.CI ∧ Tendsto r U.f F := by
  let G := F ×ˢ (atTop : Filter ℕ)
  exact ⟨_,⟨Ultrafilter.of G⟩,Prod.fst,
    ⟨Prod.snd,tendsto_snd.mono_left (Ultrafilter.of_le _)⟩,
    tendsto_fst.mono_left (Ultrafilter.of_le _)⟩

theorem net_ci {D : Type} {X : Type*} [TopologicalSpace X]
    {f : D → X} {x : X} (h : x ∈ closure (Set.range f)) :
    ∃ (I : Type) (U : UFrame I) (d : I → D),
      U.CI ∧ Tendsto (fun i => f (d i)) U.f (𝓝 x) := by
  have : (comap f (𝓝 x)).NeBot := by
    rw [comap_neBot_iff]
    intro t ht
    obtain ⟨_,⟨a,rfl⟩,ha⟩ := ((mem_closure_iff_frequently.mp h).and_eventually ht).exists
    exact ⟨a,ha⟩
  obtain ⟨I,U,d,c,hd⟩ := subnet_ci (comap f (𝓝 x))
  exact ⟨I,U,d,c,tendsto_comap_iff.mp hd⟩

theorem closure_of_finite_net {D α : Type*}
    {X : α → Type*} [∀ i, TopologicalSpace (X i)]
    {f : D → ∀ a, X a} {x : ∀ a, X a}
    (h : ∀ s : Finset α, ∃ (I : Type) (U : UFrame I) (d : I → D),
      ∀ a ∈ s, Tendsto (fun i => f (d i) a) U.f (𝓝 (x a))) :
    x ∈ closure (Set.range f) := by
  rw [mem_closure_iff]
  intro t ht hx
  obtain ⟨s,u,hu,hsub⟩ := isOpen_pi_iff.mp ht x hx
  obtain ⟨I,U,d,hlim⟩ := h s
  have : ∀ᶠ i in U.f, ∀ a ∈ s, f (d i) a ∈ u a :=
    (eventually_all_finset s).mpr fun a ha =>
      (hlim a ha).eventually ((hu a ha).1.mem_nhds (hu a ha).2)
  obtain ⟨i,hi⟩ := this.exists
  exact ⟨_,hsub hi,d i,rfl⟩

end OAI.NumberTheory.Langlands.Law

