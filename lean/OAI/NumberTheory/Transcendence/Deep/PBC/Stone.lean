module

public import OAI.NumberTheory.Transcendence.Deep.Et.Site
public import Mathlib.Topology.Separation.Profinite
public import Mathlib.Topology.Connected.Separation
import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import Mathlib.AlgebraicGeometry.PointsPi

/-!
# Covers by Stone schemes

A qc scheme has a surjection from an affine scheme with enough clopens to
separate points, all residue fields algebraically closed. Indeed take a product
of fields.

We'll use the clopens to patch, via the additive form given at the end of
the file.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PBC

open AlgebraicGeometry CategoryTheory TopologicalSpace

section

variable {ι : Type} (K : ι → Type) [∀ i, Field (K i)]

lemma aic_pi [∀ i, IsAlgClosed (K i)] : IsAIC (∀ i, K i) := by
  intro p hm hd
  let f := Pi.evalRingHom K
  choose x hx using fun i => (IsAIC.iff_isAlgClosed (K i)).mpr inferInstance _
    (hm.map (f i)) ((hm.natDegree_map _).trans_ne hd)
  refine ⟨x, funext fun i => ?_⟩
  change f i (p.eval x) = 0
  rw [← Polynomial.eval_map_apply]
  exact hx i

open PrimeSpectrum in
lemma clopen_pi (x : ∀ i, K i) : IsClopen (basicOpen x : Set (PrimeSpectrum (∀ i, K i))) := by
  have hx : x * x⁻¹ * x = x := funext fun _ => mul_inv_mul_cancel _
  have h := congrArg basicOpen hx
  rw [basicOpen_mul, basicOpen_mul, inf_right_comm, inf_idem, ← basicOpen_mul] at h
  exact PrimeSpectrum.isClopen_iff.mpr ⟨x * x⁻¹, by rw [IsIdempotentElem, ← mul_assoc, hx], by rw [h]⟩

lemma sep_pi : TotallySeparatedSpace (Sp (∀ i, K i)) := by
  change TotallySeparatedSpace (PrimeSpectrum (∀ i, K i))
  refine totallySeparatedSpace_of_t0_of_basis_clopen
    (.of_isOpen_of_subset (fun _ h => (show IsClopen _ from h).isOpen)
      PrimeSpectrum.isTopologicalBasis_basic_opens ?_)
  rintro _ ⟨x, rfl⟩
  exact clopen_pi K x

lemma residue_pi [∀ i, IsAlgClosed (K i)] (x : Sp (∀ i, K i)) :
    IsAlgClosed ((Sp (∀ i, K i)).residueField x) := by
  have stalk : IsAIC ((Sp (∀ i, K i)).presheaf.stalk x) := by
    change PrimeSpectrum (∀ i, K i) at x
    let e := StructureSheaf.stalkIso _ x
    exact ((aic_pi K).localization x.asIdeal.primeCompl _).of_surjective
      e.toRingEquiv.toRingHom e.surjective
  exact stalk.residueField

end

/-- A Stone cover for dévissage: this is just a surjection of schemes. -/
public theorem stone_cover (X : Scheme.{0}) [CompactSpace X] :
    ∃ (Y : Scheme.{0}) (f : Y ⟶ X), Surjective f ∧ IsAffine Y ∧
      TotallySeparatedSpace Y ∧ ∀ y, IsAlgClosed (Y.residueField y) := by
  let K (x : X) := (OverPoint.ofPoint x).Ω
  obtain ⟨f, hf⟩ := pointsPi_surjective (fun x => .of (K x)) X
    (fun x => (OverPoint.ofPoint x).hom)
  refine ⟨Sp (∀ x, K x), f, ⟨fun x => ?_⟩, inferInstance, sep_pi K, residue_pi K⟩
  have h : Spec.map _ ≫ f = (OverPoint.ofPoint x).hom := congrFun hf x
  exact ⟨_, (Scheme.Hom.comp_apply _ _ (default : Sp (K x))).symm.trans
    ((congrArg (fun g : Sp (K x) ⟶ X => g default) h).trans (OverPoint.center_ofPoint x))⟩

/-! ## Indexing the shrink-by-projectors trick

Given "cut by clopen" projectors with the natural laws, we can view an
object as a system of copies of itself with transition maps projectors. In
the applications, this gives the germ at a point as a filtered colimit.
To have honest identity transitions for equal indices, use an indexing
preorder with strict steps as below.
-/

namespace Chop

variable {X : Type*} [TopologicalSpace X]

-- Use X : Type in applications and allow a larger index universe.
universe w

@[ext] public structure Index (x : X) where
  set : Clopens X
  mem : x ∈ set
  height : ULift.{w} ℕ

variable {x : X}

public instance : Nonempty (Index x) := ⟨⟨⊤, trivial, ⟨0⟩⟩⟩

public instance : PartialOrder (Index x) where
  le i j := j.set ≤ i.set ∧ i.height.down ≤ j.height.down
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩
  le_antisymm _ _ h h' := Index.ext (h'.1.antisymm h.1) (ULift.ext _ _ (h.2.antisymm h'.2))

public instance : IsDirectedOrder (Index x) where
  directed i j :=
    ⟨⟨i.set ⊓ j.set, ⟨i.mem, j.mem⟩, ⟨max i.height.down j.height.down⟩⟩,
     ⟨inf_le_left, le_max_left ..⟩, ⟨inf_le_right, le_max_right ..⟩⟩

variable {i j k : Index.{w} x}

open Classical in
public def step (_h : i ≤ j) : Clopens X :=
  if i = j then ⊤ else j.set

public lemma step_refl (i : Index x) : step (le_refl i) = ⊤ := by simp [step]

public lemma step_trans (h : i ≤ j) (h' : j ≤ k) :
    step (h.trans h') = step h' ⊓ step h := by
  rcases h.eq_or_lt with rfl | h1
  · rw [step_refl, inf_top_eq]
  rcases h'.eq_or_lt with rfl | h2
  · rw [step_refl, top_inf_eq]
  rw [step, step, step, ite_eq_right (h1.trans h2).ne, ite_eq_right h1.ne, ite_eq_right h2.ne,
    inf_eq_left.mpr h'.1]

public lemma step_mem (h : i ≤ j) : x ∈ step h := by
  unfold step
  split
  · trivial
  · exact j.mem

public lemma exists_step_le (i : Index x) (U : Clopens X) (hx : x ∈ U) :
    ∃ j, ∃ h : i ≤ j, step h ≤ U := by
  let j : Index x := ⟨i.set ⊓ U, ⟨i.mem, hx⟩, ⟨i.height.down+1⟩⟩
  have ne : i ≠ j := by
    intro e
    exact (Nat.succ_ne_self i.height.down) (congrArg (fun z => z.height.down) e.symm)
  refine ⟨j, ⟨inf_le_left, Nat.le_succ _⟩, ?_⟩
  rw [step, ite_eq_right ne]
  exact inf_le_right

public lemma exists_notMem_step [TotallySeparatedSpace X] (i : Index x) {y : X} (hy : x ≠ y) :
    ∃ j, ∃ h : i ≤ j, y ∉ step h := by
  obtain ⟨U, hU, hx, hy⟩ :=
    totallySeparatedSpace_iff_exists_isClopen.mp (by infer_instance) hy
  obtain ⟨j, h, hh⟩ := exists_step_le i ⟨U, hU⟩ hx
  exact ⟨j, h, fun hy' => hy (hh hy')⟩

variable [CompactSpace X]

public lemma induction (P : Clopens X → Prop) (bot : P ⊥)
    (sup : ∀ U V, P U → P V → P (U ⊔ V))
    (loc : ∀ x : X, ∃ U : Clopens X, x ∈ U ∧ P U) : P ⊤ := by
  obtain ⟨U, hU, h⟩ := isCompact_univ.induction_on
    (p := fun s : Set X => ∃ U : Clopens X, s ⊆ ↑U ∧ P U) ⟨⊥, le_rfl, bot⟩
    (by rintro _ _ h ⟨U, hu, p⟩; exact ⟨U, h.trans hu, p⟩)
    (by
      rintro _ _ ⟨U, hu, p⟩ ⟨V, hv, q⟩
      exact ⟨_, Set.union_subset_union hu hv, sup U V p q⟩)
    (by
      intro x _
      obtain ⟨U, hx, h⟩ := loc x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hx), U, le_rfl, h⟩)
  rwa [← (top_le_iff.mp (show ⊤ ≤ U from hU))]

/-- For a system of projectors, if each point has a local cut projection
killing a, then the total cut kills a. -/
public lemma patch {A : Type*} [AddCommGroup A] (p : Clopens X → (A →+ A))
    (bot : p ⊥ = 0)
    (inf : ∀ U V, p (U ⊓ V) = (p U).comp (p V))
    (sup : ∀ U V, p (U ⊔ V) + p (U ⊓ V) = p U + p V)
    (a : A) (loc : ∀ x : X, ∃ U : Clopens X, x ∈ U ∧ p U a = 0) :
    p ⊤ a = 0 := by
  refine induction (fun U => p U a = 0) (by rw [bot]; rfl) ?_ loc
  intro U V hU hV
  simpa [inf, hU, hV] using DFunLike.congr_fun (sup U V) a

end Chop

end OAI.NumberTheory.Transcendence.Deep.PBC
