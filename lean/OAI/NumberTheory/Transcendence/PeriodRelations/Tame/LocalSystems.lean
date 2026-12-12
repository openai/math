module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.IntegralBases

/-!
# Local systems: open charts

Further corroboration of the probe/restriction convention when
used for a whole good stratum with a basis of contractible
neighborhoods. Explicit trivializations over an open cover of the
stratum, with locally constant transitions. In particular:

* Restriction to arbitrary subsets. Criterion for flat sections.
* Also integrally modulo torsion.
* A fiber indeed models the stalk (by the elementary germ criterion).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics.OpenCharts
open Set Filter Topology AlgebraicGeometry

variable {A : Type} [CommRing A]

@[expose] public section

/-- Indexing the charts; we trivialize over the interiors. -/
abbrev Zone (A : Type) [CommRing A] :=
  {u : Set (Points A) // ContractibleSpace u}

/-- Trivializations of a family of fibers H, using a model M for each chart.
They extend through u, not just on its interior. -/
abbrev Charts (R : Type) [Ring R]
    (H : Points A → Type) [∀ s, AddCommGroup (H s)] [∀ s, Module R (H s)]
    (M : Zone A → Type) [∀ u, AddCommGroup (M u)] [∀ u, Module R (M u)] :=
  ∀ u, ∀ s ∈ u.val, M u ≃ₗ[R] H s

section
variable {R : Type} [Ring R]
    {H : Points A → Type} [∀ s, AddCommGroup (H s)] [∀ s, Module R (H s)]
    {M : Zone A → Type} [∀ u, AddCommGroup (M u)] [∀ u, Module R (M u)]
    (c : Charts R H M)

/-- Transition functions locally constant on chart overlaps. -/
def LocSys : Prop :=
  ∀ u v s (hs : s ∈ interior u.val ∩ interior v.val),
    ∃ w ∈ 𝓝 s, ∀ t ∈ w, ∀ ht : t ∈ interior u.val ∩ interior v.val,
      (c u t (interior_subset ht.1)).trans (c v t (interior_subset ht.2)).symm =
      (c u s (interior_subset hs.1)).trans (c v s (interior_subset hs.2)).symm

/-- Section flat on a given subset: locally constant coordinates. -/
def Flat (x : ∀ s, H s) (D : Set (Points A)) : Prop :=
  ∀ u s (hs : s ∈ D ∩ interior u.val),
    ∃ w ∈ 𝓝 s, ∀ t ∈ w, ∀ ht : t ∈ D ∩ interior u.val,
      (c u t (interior_subset ht.2)).symm (x t) =
      (c u s (interior_subset hs.2)).symm (x s)
end

variable (X : Cell (SchFT A)) (R : Type) [Ring R] (i : ℤ)

abbrev Over (u : Set (Points A)) := X.probeB (incl u) R i
abbrev value (u : Set (Points A)) (s : Points A) (h : s ∈ u) :=
  X.evB R i (incl u) ⟨s,h⟩ (show _ = s from rfl)

abbrev restrict {u v : Set (Points A)} (h : v ⊆ u) :=
  X.resB R i (incl v) (incl u)
    ⟨Set.inclusion h, continuous_inclusion _⟩ (fun _ => rfl)

open Literal

abbrev QuotOver (u : Set (Points A)) :=
  Over X ℤ i u ⧸ Submodule.torsion ℤ (Over X ℤ i u)

/-- Simultaneous checks. -/
structure Checks (X : Cell (SchFT A)) : Prop where
  cover (s : Points A) : ∃ u : Zone A, s ∈ interior u.val
  cohom (R : Type) [Ring R] (i : ℤ) :
    ∃ c : Charts R (fun s => X.HB s R i) (fun u => Over X R i u.val),
      (∀ u s h x, c u s h x = value X R i u.val s h x) ∧
      LocSys c ∧ ∀ x D, ExtendsLocally X R i x D ↔ Flat c x D
  literal (i : ℤ) :
    ∃ c : Charts ℤ (ZLat X i) (fun u => QuotOver X i u.val),
      (∀ (u : Zone A) s h (x : Over X ℤ i u.val), c u s h (Submodule.Quotient.mk x) =
        modTor X i s (value X ℤ i u.val s h x)) ∧
      LocSys c ∧ ∀ (x : ∀ s, ZLat X i s) D, Ambient x D ↔ Flat c x D
  germ (R : Type) [Ring R] (i : ℤ) (s : Points A) :
    (∀ a, ∃ u, IsOpen u ∧ ∃ hs : s ∈ u, ∃ x, value X R i u s hs x = a) ∧
    ∀ u v (hu : u ∈ 𝓝 s) (hv : v ∈ 𝓝 s) x y,
      value X R i u s (mem_of_mem_nhds hu) x = value X R i v s (mem_of_mem_nhds hv) y ↔
      ∃ w, IsOpen w ∧ s ∈ w ∧ ∃ h : w ⊆ u, ∃ k : w ⊆ v,
        restrict X R i h x = restrict X R i k y
end

variable {X : Cell (SchFT A)} {R : Type} [Ring R] {i : ℤ}

private lemma value_res {w u : Set (Points A)} (h : w ⊆ u)
    (s : Points A) (hs : s ∈ w) (x : Over X R i u) :
    value X R i w s hs (restrict X R i h x) = value X R i u s (h hs) x :=
  X.evB_resB ..

private lemma res_res {v w u : Set (Points A)} (k : v ⊆ w) (h : w ⊆ u)
    (x : Over X R i u) :
    restrict X R i k (restrict X R i h x) = restrict X R i (k.trans h) x :=
  X.resB_trans ..

private lemma bij (g : Good X univ) (u : Zone A) (s : Points A) (hs : s ∈ u.val) :
    Function.Bijective (value X R i u.val s hs) := by
  have := u.prop
  exact g u.val (incl _) (fun _ => trivial) ⟨s,hs⟩ R i

private abbrev cohom (g : Good X univ) :
    Charts R (fun s => X.HB s R i) (fun u => Over X R i u.val) :=
  fun u s hs => LinearEquiv.ofBijective _ (bij g u s hs)

variable [StronglyLocallyContractibleSpace (Points A)]

private lemma small {s : Points A} {D} (h : D ∈ 𝓝 s) :
    ∃ u : Zone A, u.val ∈ 𝓝 s ∧ u.val ⊆ D := by
  obtain ⟨u, ⟨hu,cu⟩, huD⟩ := (contractible_basis s).mem_iff.mp h
  exact ⟨⟨u,cu⟩, hu, huD⟩

private lemma cover (s : Points A) : ∃ u : Zone A, s ∈ interior u.val := by
  obtain ⟨u,h,-⟩ := small (s := s) univ_mem
  exact ⟨u, mem_interior_iff_mem_nhds.mpr h⟩

/-- A single argument handles both cohomology itself and cohomology modulo torsion. -/
private lemma flat_criterion (g : Good X univ)
    {H : Points A → Type} [∀ s, AddCommGroup (H s)] [∀ s, Module R (H s)]
    {M : Zone A → Type} [∀ u, AddCommGroup (M u)] [∀ u, Module R (M u)]
    (c : Charts R H M)
    (π : ∀ s, X.HB s R i → H s) (p : ∀ u : Zone A, Over X R i u.val → M u)
    (surj : ∀ u, Function.Surjective (p u))
    (comp : ∀ u s hs x, c u s hs (p u x) = π s (value X R i u.val s hs x)) :
    LocSys c ∧ ∀ z D,
      (∀ a ∈ D, ∃ v ∈ 𝓝 a, ∃ x, ∀ t : v, (t : Points A) ∈ D →
        π t (value X R i v t t.prop x) = z t) ↔ Flat c z D := by
  have const (u : Zone A) (v : Set (Points A)) (w : Zone A)
      (h : w.val ⊆ v ∩ u.val) (s t : Points A) (hs : s ∈ w.val) (ht : t ∈ w.val)
      (x : Over X R i v) :
      (c u t (h ht).2).symm (π t (value X R i v t (h ht).1 x)) =
      (c u s (h hs).2).symm (π s (value X R i v s (h hs).1 x)) := by
    obtain ⟨y,hy⟩ := (bij g u s (h hs).2).2 (value X R i v s (h hs).1 x)
    have res : restrict X R i (h.trans inter_subset_left) x =
        restrict X R i (h.trans inter_subset_right) y :=
      (bij g w s hs).1 (by rw [value_res,value_res,hy])
    have ev := congrArg (value X R i w t ht) res
    rw [value_res,value_res] at ev
    rw [ev, ← hy, ← comp, ← comp, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

  constructor
  · intro v u s hs
    obtain ⟨w, hw, h⟩ := small (inter_mem
      (mem_interior_iff_mem_nhds.mp hs.1)
      (mem_interior_iff_mem_nhds.mp hs.2))
    refine ⟨w, hw, fun t ht _ => LinearEquiv.ext fun b => ?_⟩
    obtain ⟨x, rfl⟩ := surj v b
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, comp, comp]
    exact const u _ w h s t (mem_of_mem_nhds hw) ht x

  intro z D
  constructor
  · intro ha u s hs
    obtain ⟨v, hv, x, hx⟩ := ha s hs.1
    obtain ⟨w, hw, h⟩ := small (inter_mem hv (mem_interior_iff_mem_nhds.mp hs.2))
    refine ⟨w, hw, fun t ht ht' => ?_⟩
    have eq := const u _ w h s t (mem_of_mem_nhds hw) ht x
    rw [hx ⟨t,(h ht).1⟩ ht'.1, hx ⟨s,mem_of_mem_nhds hv⟩ hs.1] at eq
    exact eq

  · intro hf s hs
    obtain ⟨u,hu⟩ := cover s
    obtain ⟨w,hw,h⟩ := hf u s ⟨hs,hu⟩
    obtain ⟨x,hx⟩ := surj u ((c u s (interior_subset hu)).symm (z s))
    refine ⟨w ∩ interior u.val, inter_mem hw (isOpen_interior.mem_nhds hu),
      restrict X R i (inter_subset_right.trans interior_subset) x, fun t ht => ?_⟩
    rw [value_res, ← comp, hx, ← h t t.prop.1 ⟨ht,t.prop.2⟩, LinearEquiv.apply_symm_apply]

open Literal Submodule

private lemma map_torsion {S : Type} [CommRing S] {M N : Type}
    [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (e : M ≃ₗ[S] N) :
    map e.toLinearMap (torsion S M) = torsion S N := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply, mem_torsion_iff, mem_torsion_iff]
  simp only [Submonoid.smul_def, ← map_smul e, EmbeddingLike.map_eq_zero_iff]

private abbrev literal (g : Good X univ) :
    Charts ℤ (ZLat X i) (fun u => QuotOver X i u.val) :=
  fun u s h => Quotient.equiv _ _ (cohom g u s h) (map_torsion _)

public theorem verified (g : Good X univ) : Checks X where
  cover := cover
  cohom R _ i :=
    ⟨cohom g, fun _ _ _ _ => rfl,
      flat_criterion (i := i) g (cohom g) (fun _ => id) (fun _ => id)
        (fun _ => Function.surjective_id) (fun _ _ _ _ => rfl)⟩
  literal i :=
    ⟨literal g, fun _ _ _ _ => rfl,
      flat_criterion g (literal g)
        (fun s => modTor X i s) (fun _ => Submodule.Quotient.mk)
        (fun _ => mkQ_surjective _) (fun _ _ _ _ => rfl)⟩
  germ R _ i s := by
    constructor
    · intro a
      obtain ⟨u,hu⟩ := cover s
      obtain ⟨x,hx⟩ := (bij g u s (interior_subset hu)).2 a
      exact ⟨_, isOpen_interior, hu, restrict X R i interior_subset x, by rw [value_res,hx]⟩
    intro u v hu hv x y
    constructor
    · intro h
      obtain ⟨w,hw,hw'⟩ := small (inter_mem hu hv)
      have e : restrict X R i (hw'.trans inter_subset_left) x =
          restrict X R i (hw'.trans inter_subset_right) y :=
        (bij g w s (mem_of_mem_nhds hw)).1 (by rw [value_res,value_res,h])
      refine ⟨_, isOpen_interior, mem_interior_iff_mem_nhds.mpr hw,
        interior_subset.trans (hw'.trans inter_subset_left),
        interior_subset.trans (hw'.trans inter_subset_right), ?_⟩
      simpa only [res_res] using congrArg (restrict X R i interior_subset) e
    · rintro ⟨w,-,hs,h,k,e⟩
      rw [← value_res h s hs, e, value_res]

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics.OpenCharts

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
open AlgebraicGeometry CategoryTheory

/-! ## Additional pointers for the absolute-points convention -/

public lemma absolute_an {S : Scheme.{0}} (π : S ⟶ Sp ℚ) :
    IsHomeomorph (Subtype.val : π.An (Sp.pt (algebraMap ℚ ℂ)) → S.pt ℂ) := by
  have h (s : S.pt ℂ) : π.pt s = Sp.pt (algebraMap ℚ ℂ) :=
    Sp.ptEquiv.injective (Subsingleton.elim ..)
  let e : π.An (Sp.pt (algebraMap ℚ ℂ)) ≃ₜ S.pt ℂ :=
    { toFun := Subtype.val
      invFun := fun s => ⟨s, h s⟩
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact e.isHomeomorph

public lemma absolute_sft (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] :
    IsSFT (Sp.map (algebraMap ℚ A)) ∧
    ∀ Y : SchFT A, IsSFT (Y.π ≫ Sp.map (algebraMap ℚ A)) := by
  have : IsSFT (Sp.map (algebraMap ℚ A)) := by
    refine { toLocallyOfFiniteType := ?_ }
    exact HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact ⟨this, fun _ => inferInstance⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Semantics
