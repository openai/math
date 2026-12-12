module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Germ
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Soft
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Uniformity

/-!
# Flabbiness of the sheaf of test cochains

On a metrizable space, every section on an arbitrary subspace
is represented by a global cochain.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial TopologicalSpace Set Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti.Test


/-- Glue local choices along a set, with a *finite* set of choices
serving at each point (all good there), used also on a neighborhood
in the ambient space. -/
theorem select_finitely {Z : Type*} [TopologicalSpace Z] [MetrizableSpace Z]
    {B : Type*} [Nonempty B] (W : Set Z) (R : Z → B → Prop)
    (h : ∀ x ∈ W, ∃ b, ∀ᶠ y in 𝓝[W] x, R y b) :
    ∃ f : Z → B, ∀ x ∈ W, ∃ S : Set B, S.Finite ∧
      (∀ b ∈ S, R x b) ∧ ∀ᶠ y in 𝓝 x, f y ∈ S := by
  classical
  choose b hb using fun x : W => h x x.property
  choose t ht hc hr using fun x => exists_mem_nhds_isClosed_subset
    (eventually_nhdsWithin_iff.mp (hb x))
  let O := ⋃ x, interior (t x)
  have hO : IsOpen O := isOpen_iUnion fun _ => isOpen_interior
  let : ParacompactSpace O := by
    let := metrizableSpaceMetric O
    infer_instance
  obtain ⟨v, -, hv, hlf, hvt⟩ := precise_refinement
    (fun x => (Subtype.val : O → Z) ⁻¹' interior (t x))

    (fun _ => isOpen_interior.preimage continuous_subtype_val)
    (by rw [← preimage_iUnion]; exact eq_univ_of_forall (fun z => z.property))
  choose i hi using fun z : O => mem_iUnion.mp (hv.symm ▸ mem_univ z)
  refine ⟨fun y => if hy : y ∈ O then b (i ⟨y, hy⟩) else Classical.ofNonempty,
    fun x hx => ?_⟩
  have hxO : x ∈ O := mem_iUnion.mpr
    ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (ht ⟨x, hx⟩)⟩
  let z : O := ⟨x, hxO⟩
  refine ⟨_, (hlf.closure.point_finite z).image b, ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    have hvj : closure (v j) ⊆ Subtype.val ⁻¹' t j :=
      closure_minimal (fun y hy => show y.val ∈ t j from interior_subset (hvt j hy))
        ((hc j).preimage continuous_subtype_val)
    exact hr j (hvj hj) hx
  · rw [show 𝓝 x = _ from (hO.isOpenEmbedding_subtypeVal.map_nhds_eq z).symm, eventually_map]
    filter_upwards [hlf.closure.eventually_subset (fun _ => isClosed_closure) z] with y hy
    rw [dite_eq_left y.property]
    exact mem_image_of_mem _ (hy (subset_closure (hi y)))


variable {X : Test} [MetrizableSpace X] {A : Type} [AddCommGroup A]
variable {i : ℤ} {W : Set X}

/-- Any section along an arbitrary subset has a global representative. -/
theorem exists_germ_on {s} (hs : ((X.sheaf A).sheets i).On W s) :
    ∃ c : (X.cochain A).E i, ∀ x ∈ W, (X.germ x).f i c = s x := by
  obtain ⟨f, hf⟩ := select_finitely W
    (fun x (d : (X.cochain A).E i) => (X.germ x).f i d = s x) (by
      intro x hx
      obtain ⟨d, e⟩ := surjective_germ (s x)
      exact ⟨d, ((global_germ d).on W).eventuallyEq hs hx e⟩)
  -- Select a representative for each simplex according to its first vertex.
  cases i with
  | negSucc i =>
    refine ⟨0, fun x hx => ?_⟩
    have := isGE_stalk (x := x) (A := A) (.negSucc i) (by omega)
    exact Subsingleton.elim _ _
  | ofNat n =>
    let i := Int.ofNat n
    let c : (X.cochain A).E i := fun σ => f (X.eval σ (vertex 0)) σ
    refine ⟨c, fun x hx => ?_⟩
    obtain ⟨S, hS, he, hf⟩ := hf x hx
    have hfx := he (f x) hf.self_of_nhds

    -- All nearby choices agree on some open neighborhood.
    choose U hu heq using fun d : S => germ_eq.mp ((he _ d.property).trans hfx.symm)
    let := hS.fintype
    have hu' : (⋂ d, (U d : Set X)) ∈ 𝓝 x :=
      iInter_mem.mpr fun d => (U d).isOpen.mem_nhds (hu d)
    obtain ⟨V, hv, ho, hxv⟩ := mem_nhds_iff.mp (inter_mem hf hu')
    refine Eq.trans (germ_eq.mpr ⟨⟨V, ho⟩, hxv, ?_⟩) hfx
    refine (res_eq_iff n rfl _ _).mpr fun σ hσ => ?_
    let d : S := ⟨_, (hv (hσ (vertex 0))).1⟩
    exact (res_eq_iff n rfl _ _).mp (heq d) σ (fun p => mem_iInter.mp (hv (hσ p)).2 d)


theorem extends_sheets : ((X.sheaf A).sheets i).Extends W := by
  refine Sheets.extends_of_on fun s hs => ?_
  obtain ⟨c, hc⟩ := exists_germ_on hs
  exact ⟨_, global_germ c, hc⟩

theorem flabby : ((X.sheaf A).sheets i).Flabby := fun _ _ => extends_sheets

theorem soft : ((X.sheaf A).sheets i).Soft := fun _ _ => extends_sheets

theorem surjective_toGlobal : Function.Surjective ((X.toGlobal A).f i) := by
  intro s
  have hs : ((X.sheaf A).sheets i).Global (fun x =>
      ((X.sheaf A).sectionEval _ x ()).f i s) :=
    Sheets.Hom.isGlobal s
  obtain ⟨c, hc⟩ := exists_germ_on (hs.on univ)
  exact ⟨c, CxSh.section_ext fun x _ => hc x trivial⟩

variable {Y : Type} [TopologicalSpace Y]

theorem flabby_pull (f : C(Y, X)) (hf : IsEmbedding f) :
    ((TopSite.map f).pullSheets ((X.sheaf A).sheets i)).Flabby :=
  fun _ _ => extends_sheets.pull f hf

theorem exists_germ_pull (f : C(Y, X)) (hf : IsEmbedding f) {s}
    (hs : ((TopSite.map f).pullSheets ((X.sheaf A).sheets i)).Global s) :
    ∃ c : (X.cochain A).E i, ∀ y, (X.germ (f y)).f i c = s y := by
  obtain ⟨t, ht, he⟩ := Sheets.exists_on_image f hf (hs.on univ)
  obtain ⟨c, hc⟩ := exists_germ_on ht
  exact ⟨c, fun y => (hc _ ⟨y, trivial, rfl⟩).trans (he y)⟩

end OAI.NumberTheory.Transcendence.Betti.Test
