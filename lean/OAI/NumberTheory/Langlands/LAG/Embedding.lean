module

public import OAI.NumberTheory.Langlands.FRep.Algebraic

/-!
# Embeddings by coordinates, and semisimple coordinate embeddings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LAG

open Function Set

variable (k : Type) [Field k]
  {X Y Z : Type*} [Coord k X] [Coord k Y] [Coord k Z]

/-- An embedding by coordinates. Implies injectivity.
If X is affine then the range is closed. -/
structure CoordEmbedding (f : X → Y) : Prop where
  regular : Regular k f
  pull_surjective : Surjective regular.pull

variable {k} {f : X → Y} {g : Y → Z}

namespace CoordEmbedding

lemma extend (hf : CoordEmbedding k f) {p : X → k} (hp : Regular k p) :
    ∃ q : Y → k, Regular k q ∧ q ∘ f = p := by
  obtain ⟨q, hq⟩ := hf.pull_surjective ⟨p, hp.mem⟩
  exact ⟨q.val, regular_iff_mem.mpr q.property, congrArg Subtype.val hq⟩

lemma induced (hf : CoordEmbedding k f) :
    coord k X = (coord k Y).map (precomp k f) := by
  apply le_antisymm _ (Subalgebra.map_le.mpr hf.regular)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := hf.extend (regular_iff_mem.mpr hp)
  exact ⟨q, hq.mem, rfl⟩

lemma of_induced (h : coord k X = (coord k Y).map (precomp k f)) :
    CoordEmbedding k f :=
  ⟨regular_of_induced h, (regular_of_induced h).pull_surjective_of_induced h⟩

lemma injective (hf : CoordEmbedding k f) : Injective f := by
  intro x y h
  apply eq_of_forall_regular k
  intro p hp
  obtain ⟨q, -, rfl⟩ := hf.extend hp
  exact congrArg q h

lemma comp (hg : CoordEmbedding k g) (hf : CoordEmbedding k f) :
    CoordEmbedding k (g ∘ f) :=
  ⟨hg.regular.comp hf.regular, hf.pull_surjective.comp hg.pull_surjective⟩

lemma of_comp (h : CoordEmbedding k (g ∘ f)) (hg : Regular k g) (hf : Regular k f) :
    CoordEmbedding k f :=
  ⟨hf, Surjective.of_comp (g := hg.pull) h.pull_surjective⟩

lemma regular_iff (hg : CoordEmbedding k g) :
    Regular k f ↔ Regular k (g ∘ f) :=
  regular_iff_of_induced hg.induced

lemma comp_iff (hg : CoordEmbedding k g) :
    CoordEmbedding k (g ∘ f) ↔ CoordEmbedding k f :=
  ⟨fun h => h.of_comp hg.regular (hg.regular_iff.mpr h.regular), hg.comp⟩

lemma congr (hf : CoordEmbedding k f) {f' : X → Y} (h : ∀ x, f x = f' x) :
    CoordEmbedding k f' :=
  funext h ▸ hf

lemma id : CoordEmbedding k (fun x : X => x) :=
  ⟨regular_id, surjective_id⟩

lemma of_leftInverse (hf : Regular k f) {r : Y → X} (hr : Regular k r)
    (h : LeftInverse r f) : CoordEmbedding k f :=
  (id.congr fun x => (h x).symm).of_comp hr hf

lemma subtype_val {p : X → Prop} : CoordEmbedding k (Subtype.val : Subtype p → X) :=
  of_induced rfl

lemma subgroup_subtype [Group X] (H : Subgroup X) :
    CoordEmbedding k H.subtype := subtype_val

lemma units [Monoid X] : CoordEmbedding k (fun u : Xˣ => (u.val, u⁻¹.val)) :=
  of_induced rfl

lemma piMap {ι : Type*} {X Y : ι → Type*} [∀ i, Coord k (X i)] [∀ i, Coord k (Y i)]
    {f : ∀ i, X i → Y i} (hf : ∀ i, CoordEmbedding k (f i)) :
    CoordEmbedding k (fun (x : ∀ i, X i) i => f i (x i)) := by
  have hr : Regular k (fun (x : ∀ i, X i) i => f i (x i)) :=
    regular_pi (fun i => (hf i).regular.comp (regular_apply i))
  refine of_induced (le_antisymm (iSup_le fun i => Subalgebra.map_le.mpr ?_)
    (Subalgebra.map_le.mpr hr))
  intro p hp
  obtain ⟨q, hq, rfl⟩ := (hf i).extend (regular_iff_mem.mpr hp)
  exact ⟨_, (hq.comp (regular_apply i)).mem, rfl⟩

lemma zClosed_range [Affine k X] (hf : CoordEmbedding k f) : ZClosed k (range f) := by
  intro y hy
  have hk : RingHom.ker hf.regular.pull.toRingHom ≤ RingHom.ker (point k y).toRingHom := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    refine hy p.property (forall_mem_range.mpr fun x => ?_)
    exact congrFun (congrArg Subtype.val hp) x
  obtain ⟨x, hx⟩ := Affine.point_surjective
    (hf.regular.pull.liftOfSurjective hf.pull_surjective (point k y) hk)
  refine ⟨x, point_injective k ?_⟩
  rw [← hf.regular.point_comp_pull, hx, AlgHom.liftOfSurjective_comp]

lemma zClosure_eq (hf : CoordEmbedding k f) {s : Set X} :
    zClosure k s = f ⁻¹' zClosure k (f '' s) :=
  hf.regular.zClosure_eq_preimage hf.pull_surjective

open Topology TopologicalSpace

variable [TopologicalSpace k] [TopologicalSpace X] [TopologicalSpace Y]
  [CompatibleTopology k X] [CompatibleTopology k Y]

lemma isEmbedding (hf : CoordEmbedding k f) : IsEmbedding f := by
  have h : @CompatibleTopology k _ _ X _ (TopologicalSpace.induced f inferInstance) := by
    let := TopologicalSpace.induced f inferInstance
    exact compatibleTopology_of_induced ⟨rfl⟩ hf.induced
  exact ⟨⟨(CompatibleTopology.eq (k := k)).trans h.eq.symm⟩, hf.injective⟩

lemma isClosedEmbedding [T1Space k] [Affine k X] (hf : CoordEmbedding k f) :
    IsClosedEmbedding f :=
  ⟨hf.isEmbedding, hf.zClosed_range.isClosed⟩

end CoordEmbedding
end OAI.NumberTheory.Langlands.LAG

/-! ## Semisimple coordinate embeddings -/

namespace OAI.NumberTheory.Langlands.LAG

open FRep

variable {k : Type} [Field k]
  {G : Type*} [Group G] [Coord k G]

variable (k G) in
/-- There is a semisimple algebraic representation whose matrix coefficients,
including those of the inverse, generate the coordinate algebra. -/
def HasSemisimpleEmbedding : Prop :=
  ∃ X : FRep k G, X.Semisimple ∧ CoordEmbedding k X.ρ.asGroupHom

variable {ι : Type} [Finite ι]

section
omit [Coord k G]

-- Extract a single block by precomposing with inclusion and postcomposing with projection.
variable (X : ι → FRep k G) [DecidableEq ι]

private def block (i : ι) : Module.End k (pi X) → Module.End k (X i) :=
  fun e => (LinearMap.proj i).comp
    (e.comp (LinearMap.single k (fun j => (X j).V) i))

private lemma regular_block (i : ι) : Regular k (block X i) := by
  refine regular_linearMap_iff.mpr fun x p => ?_
  let j : (pi X).V := LinearMap.single k (fun j => (X j).V) i x
  let q : (pi X) →ₗ[k] k := p.comp (LinearMap.proj i)
  exact regular_dual (q.comp (LinearMap.applyₗ j))

private lemma block_ρ (i : ι) (g : G) : block X i ((pi X).ρ g) = (X i).ρ g := by
  apply LinearMap.ext
  intro x
  change (X i).ρ g ((Pi.single i x : ∀ j, (X j).V) i) = _
  rw [Pi.single_eq_same]

end

variable [RegularGroup k G]

lemma coordEmbedding_pi {X : ι → FRep k G}
    (hx : CoordEmbedding k (fun g i => (X i).ρ.asGroupHom g)) :
    CoordEmbedding k (pi X).ρ.asGroupHom := by
  classical
  have ha : (pi X).Algebraic :=
    algebraic_pi fun i => algebraic_iff_asGroupHom.mpr (hx.regular.apply i)
  have hr : Regular k (fun (u : (Module.End k (pi X))ˣ) i =>
      (block X i u.val, block X i u⁻¹.val)) :=
    regular_pi fun i => ((regular_block X i).comp regular_id.units_val).prodMk
      ((regular_block X i).comp regular_id.inv.units_val)
  refine CoordEmbedding.of_comp ?_ hr (algebraic_iff_asGroupHom.mp ha)
  refine ((CoordEmbedding.piMap fun i => CoordEmbedding.units).comp hx).congr fun g => ?_
  exact funext fun i => Prod.ext (block_ρ X i g).symm (block_ρ X i g⁻¹).symm

lemma HasSemisimpleEmbedding.of_pi {X : ι → FRep k G}
    (hx : CoordEmbedding k (fun g i => (X i).ρ.asGroupHom g))
    (hs : ∀ i, (X i).Semisimple) : HasSemisimpleEmbedding k G :=
  ⟨_, Semisimple.pi hs, coordEmbedding_pi hx⟩

lemma HasSemisimpleEmbedding.of_pi_taut
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)]
    (f : G →* ∀ i, (Module.End k (V i))ˣ) (hf : CoordEmbedding k f)
    (hs : ∀ i, ((taut k (V i)).comp ((Pi.evalMonoidHom _ i).comp f)).Semisimple) :
    HasSemisimpleEmbedding k G := by
  refine of_pi ?_ hs
  refine hf.congr fun _ => funext fun _ => Units.ext ?_
  rfl

end OAI.NumberTheory.Langlands.LAG
