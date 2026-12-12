import OAI.Geometry.Skein.FramedFamily.SmoothGerms

/-!
Compatible germs along finitely many closed subsets of a normal space extend simultaneously.
-/

namespace OAI.Topology.GermGluing

noncomputable section

open Set Filter _root_.Topology

variable {X : Type*} [TopologicalSpace X] [NormalSpace X] {Y : Type*}

/-- Glue germs along two closed sets. -/
lemma pair {s t : Set X} (cs : IsClosed s) (ct : IsClosed t) {f g : X → Y}
    (compat : f =ᶠ[𝓝ˢ (s ∩ t)] g) :
    ∃ h, h =ᶠ[𝓝ˢ s] f ∧ h =ᶠ[𝓝ˢ t] g := by
 classical
 obtain ⟨w, o, l, e⟩ := mem_nhdsSet_iff_exists.mp compat
 have d : Disjoint (s \ w) (t \ w) := disjoint_left.mpr fun _ a b => a.2 (l ⟨a.1, b.1⟩)
 obtain ⟨u, v, ou, ov, m, n, r⟩ := normal_separation (cs.sdiff o) (ct.sdiff o) d
 let h x := if x ∈ u then f x else g x
 have mu : s ⊆ u ∪ w := by rw [union_comm]; exact sdiff_subset_iff.mp m
 have nv : t ⊆ v ∪ w := by rw [union_comm]; exact sdiff_subset_iff.mp n
 refine ⟨h, ?_, ?_⟩
 · filter_upwards [(ou.union o).mem_nhdsSet.mpr mu] with x hx
   exact if p : x ∈ u then ite_eq_left p else
      (ite_eq_right p).trans (e (hx.resolve_left p)).symm
 · filter_upwards [(ov.union o).mem_nhdsSet.mpr nv] with x hx
   exact if p : x ∈ u then (ite_eq_left p).trans (e (hx.resolve_left (disjoint_left.mp r p)))
      else ite_eq_right p

variable {ι : Type*}

lemma finite {a : Set ι} (fin : a.Finite) {s : ι → Set X}
    (c : ∀ i ∈ a, IsClosed (s i)) (f : ι → X → Y)
    (compat : ∀ i ∈ a, ∀ j ∈ a, f i =ᶠ[𝓝ˢ (s i ∩ s j)] f j)
    (defaultF : X → Y) :
    ∃ h, ∀ i ∈ a, h =ᶠ[𝓝ˢ (s i)] f i := by
 induction a, fin using Set.Finite.induction_on with
 | empty => exact ⟨defaultF,fun _ m => m.elim⟩
 | @insert i a _ fin ih =>
    have c' : ∀ j ∈ a, IsClosed (s j) := fun _ m => c _ (Or.inr m)
    obtain ⟨g, e⟩ := ih c' (fun _ p _ q => compat _ (Or.inr p) _ (Or.inr q))
    have mi : i ∈ insert i a := Or.inl rfl
    have k : f i =ᶠ[𝓝ˢ (s i ∩ (⋃ j ∈ a, s j))] g := by
      apply mem_nhdsSet_iff_forall.mpr
      rintro x ⟨m, l⟩
      obtain ⟨j, p, q⟩ := mem_iUnion₂.mp l
      exact ((compat i mi j (Or.inr p)).filter_mono
         (nhds_le_nhdsSet (show x ∈ s i ∩ s j from ⟨m, q⟩))).trans
           ((e j p).filter_mono (nhds_le_nhdsSet q)).symm
    obtain ⟨h, l, m⟩ := pair (c _ mi) (fin.isClosed_biUnion c') k
    refine ⟨h, ?_⟩
    rintro j (rfl|p)
    · exact l
    · exact (m.filter_mono (nhdsSet_mono (subset_biUnion_of_mem p))).trans (e j p)

end

end OAI.Topology.GermGluing
