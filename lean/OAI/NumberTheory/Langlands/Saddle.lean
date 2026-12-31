module

public import OAI.NumberTheory.Langlands.PlacesGalois
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.AlgClosure.Countable
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Separation.Profinite

/-! # Equivariant retraction onto the local group -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX


open Function TopologicalSpace Topology
open scoped Classical

private lemma inject_real (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] [Nonempty X] :
    ∃ f : X → ℝ, Continuous f ∧ Injective f := by
  obtain ⟨s, hs, hc, hb⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  have hne : s.Nonempty := by
    obtain ⟨u, hu, _⟩ := hb.mem_nhds_iff.mp (Filter.univ_mem (f := 𝓝 (Classical.ofNonempty : X)))
    exact ⟨_, hu⟩
  obtain ⟨u, rfl⟩ := hc.exists_eq_range hne
  let f (x : X) (n : ℕ) : Bool := if x ∈ u n then true else false
  let e := cantorSetHomeomorphNatToBool.symm
  refine ⟨Subtype.val ∘ e ∘ f, continuous_subtype_val.comp (e.continuous.comp ?_),
    Subtype.val_injective.comp (e.injective.comp ?_)⟩
  · refine continuous_pi fun n => Continuous.if ?_ continuous_const continuous_const
    have hu : IsClopen (u n) := hs (Set.mem_range_self n)
    simp [hu.frontier_eq]
  · intro x y h
    by_contra hne
    obtain ⟨_, ⟨n, rfl⟩, hx, hy⟩ := hb.mem_nhds_iff.mp (isOpen_compl_singleton.mem_nhds hne)
    have hy' : y ∉ u n := fun h => hy h rfl
    simpa [f, hx, hy'] using congrFun h n

/-- Maximize f(g*j(h)⁻¹) to get an equivariant coordinate k(g). -/
private lemma exists_right
    {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    [T2Space G] [CompactSpace G] [CompactSpace H]
    [TotallyDisconnectedSpace G] [SecondCountableTopology G]
    (j : H →ₜ* G) (hj : Injective j) :
    ∃ k : G → H, Continuous k ∧ k 1 = 1 ∧ ∀ g h, k (g * j h) = k g * h := by
  obtain ⟨f, hf, hi⟩ := inject_real G
  let w (g : G) (h : H) := f (g * (j h)⁻¹)
  have ex (g : G) : ∃ a, ∀ h, w g h ≤ w g a := by
    have cw : Continuous (w g) := hf.comp (continuous_const.mul (map_continuous j).inv)
    obtain ⟨a, -, ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cw.continuousOn
    exact ⟨_, fun h => ha (Set.mem_univ h)⟩
  choose k hk using ex
  have iff (g a) : k g = a ↔ ∀ h, w g h ≤ w g a := by
    constructor
    · rintro rfl
      exact hk g
    · intro ha
      exact hj (inv_injective <| mul_left_cancel (hi ((ha _).antisymm (hk g _))))
  have eqn (g : G) (h : H) : k (g * j h) = k g * h := by
    refine (iff _ _).mpr fun t => ?_
    simpa [w, mul_assoc] using hk g (t * h⁻¹)
  have graph : IsClosed {p : G × H | k p.1 = p.2} := by
    simp_rw [iff, Set.ofPred_forall]
    exact isClosed_iInter fun h => isClosed_le
      (hf.comp (continuous_fst.mul continuous_const))
      (hf.comp (continuous_fst.mul ((map_continuous j).comp continuous_snd).inv))
  have ck : Continuous k := by
    refine continuous_iff_isClosed.mpr fun s hs => ?_
    convert ((graph.inter (hs.preimage continuous_snd)).isCompact.image continuous_fst).isClosed using 1
    ext
    simp
  refine ⟨fun g => (k 1)⁻¹ * k g, continuous_const.mul ck, inv_mul_cancel _, fun g h => ?_⟩
  dsimp only
  rw [eqn, mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.GCX

namespace OAI.NumberTheory.Langlands.Place

open BlochKato

variable {K : Type} [Field K] [NumberField K] (v : Place K)

private theorem exists_saddle :
    ∃ k : AbsGal K → AbsGal v.Comp,
      Continuous k ∧ k 1 = 1 ∧ ∀ g h, k (g * v.loc.galMap h) = k g * h :=
  TP.CMP.GCX.exists_right v.loc.galMap v.galMap_loc_injective

/-- Continuous right-equivariant coordinate, identity on the local group. -/
def saddle : AbsGal K → AbsGal v.Comp := v.exists_saddle.choose

theorem continuous_saddle : Continuous v.saddle := v.exists_saddle.choose_spec.1

theorem saddle_one : v.saddle 1 = 1 := v.exists_saddle.choose_spec.2.1

theorem saddle_mul (g h) : v.saddle (g * v.loc.galMap h) = v.saddle g * h :=
  v.exists_saddle.choose_spec.2.2 g h

end OAI.NumberTheory.Langlands.Place

