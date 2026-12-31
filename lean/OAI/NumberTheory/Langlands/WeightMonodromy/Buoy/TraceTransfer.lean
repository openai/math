module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Component
public import OAI.NumberTheory.Langlands.GMMatrix
public import OAI.NumberTheory.Langlands.TraceSpectra
import OAI.NumberTheory.Langlands.GM.Tannaka
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.FRepExact
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.RootsExact
import OAI.NumberTheory.Langlands.LAG.Char

/-!
# Spectral detection of connected components

Two representations of a profinite group with matching spectra on a dense set
give the same quotient on components (`ker_pi_eq`). Follows P7 lem:components.
No semisimplicity hypothesis needed: it suffices that the component detector
is a *subquotient* of a tensor construction.

This and Buoy.Field are supplements; the degree estimate itself doesn't need the
component lemma as our proof uses the reference member's component quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Buoy

set_option autoImplicit false

open Degree GM LAG

variable {k l : Type} [Field k] [Field l]
variable {ι : AlgClosure ℚ →+* k} {ι' : AlgClosure ℚ →+* l}

open _root_.Polynomial in
private lemma finite_one [CharZero k] [IsAlgClosed k] {V : Type}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (A : V →ₗ[k] V) {d : ℕ} (hd : d ≠ 0) (hpow : A ^ d = 1)
    (h : ∀ z ∈ A.charpoly.roots, z = 1) : A = 1 := by
  have no := nodup_roots ((separable_X_pow_sub_C (1 : k) (Nat.cast_ne_zero.mpr hd)
    one_ne_zero).of_dvd (minpoly.dvd k A (by simp [hpow])))
  have sub := roots.le_of_dvd A.charpoly_monic.ne_zero A.minpoly_dvd_charpoly
  suffices div : minpoly k A ∣ X - C 1 by
    simpa [sub_eq_zero] using minpoly.dvd_iff.mp div
  rw [IsAlgClosed.dvd_iff_roots_le_roots (minpoly.ne_zero A.isIntegral) (X_sub_C_ne_zero _),
    Multiset.le_iff_subset no, roots_X_sub_C]
  exact fun z hz => Multiset.mem_singleton.mpr (h z (Multiset.mem_of_le sub hz))

section Tensor

variable {G H : Type} [Group G] [Group H]

private lemma closed_root [Coord k G] {X : FRep k G} (hx : X.Algebraic) (z : k) :
    ZClosed k {g | z ∈ X.roots g} := by
  simp only [FRep.roots, Polynomial.mem_roots (X.charpoly_monic _).ne_zero, Polynomial.IsRoot]
  simp only [FRep.charpoly, LinearMap.eval_charpoly]
  refine zClosed_eq ((regular_det k X).comp' ?_) regular_const
  rw [regular_linearMap_iff]
  intro v p
  simp only [LinearMap.sub_apply, map_sub]
  exact regular_const.sub (hx v p)

private lemma roots_sub {A B : FRep k G} (h : A.IsSubquotient B) (g : G) :
    A.roots g ⊆ B.roots g := by
  obtain ⟨_, _, _, e, f⟩ := h.exists_ses
  rw [e.roots, f.roots]
  exact fun _ hz => Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hz)))

variable [IsAlgClosed k] [IsAlgClosed l]

-- Put any tensor-generated in a construction whose spectra transfer.
private lemma host (ι : AlgClosure ℚ →+* k) (ι' : AlgClosure ℚ →+* l)
    {X D : FRep k G} (Y : FRep l H) (h : X.TensorGenerated D) :
    ∃ A B, D.IsSubquotient A ∧ Y.TensorGenerated B ∧
      ∀ x y, SameRoots ι ι' (X.roots x) (Y.roots y) → SameRoots ι ι' (A.roots x) (B.roots y) := by
  induction h with
  | self => exact ⟨_, _, .refl _, .self, fun _ _ => id⟩
  | one =>
      exact ⟨_, _, .refl _, .one, fun x y _ => by
        simpa using SameRoots.singleton (ι := ι) (ι' := ι') 1⟩
  | sub _ h ih =>
      obtain ⟨_, _, a, b, s⟩ := ih
      exact ⟨_, _, h.isSubquotient.trans a, b, s⟩
  | dual _ ih =>
      obtain ⟨_, _, a, b, s⟩ := ih
      refine ⟨_, _, a.dual, b.dual, fun x y hs => ?_⟩
      rw [FRep.roots_dual, FRep.roots_dual]
      exact (s x y hs).inv
  | prod _ _ i j =>
      obtain ⟨_, _, a, b, s⟩ := i
      obtain ⟨_, _, a', b', s'⟩ := j
      refine ⟨_, _, a.prod a', b.prod b', fun x y hs => ?_⟩
      rw [FRep.roots_prod, FRep.roots_prod]
      exact (s x y hs).add (s' x y hs)
  | tensor _ _ i j =>
      obtain ⟨_, _, a, b, s⟩ := i
      obtain ⟨_, _, a', b', s'⟩ := j
      refine ⟨_, _, a.tensor a', b.tensor b', fun x y hs => ?_⟩
      rw [FRep.roots_tensor, FRep.roots_tensor]
      exact (s x y hs).tensor (s' x y hs)

end Tensor

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
variable [IsAlgClosed k] [IsAlgClosed l]

-- If the second group's identity is in the Zariski closure of spectra-matches for
-- a given component of the first group, that component must be the identity.
private lemma identity [CharZero k] {G : Subgroup (Gl n k)} {H : Subgroup (Gl m l)} {g : G}
    (hc : ZClosed k (G : Set (Gl n k))) {S : Set H} (hd : 1 ∈ zClosure l S)
    (hs : ∀ y ∈ S, ∃ x, proj k G g = proj k G x ∧
      SameRoots ι ι' ((taut G).roots x) ((taut H).roots y)) :
    proj k G g = 1 := by
  -- D: representation detecting the components (regular representation of quotient).
  obtain ⟨D, a, ker⟩ := detector hc
  have one (x : G) : proj k G x = 1 ↔ D.ρ x = 1 := by
    rw [proj_one, ← MonoidHom.mem_ker, ker]; rfl
  rw [one]
  apply finite_one _ (d := Nat.card (components k G)) Nat.card_pos.ne'
  · rw [← map_pow, ← one, map_pow]
    exact pow_card_eq_one'
  intro z hz
  -- Show any eigenvalue z of D(g) is 1. Take transferable hosts A,B.
  obtain ⟨A, B, sub, b, spec⟩ := host ι ι' (taut H) (tensorGenerated_iff.mpr a)
  have hit : ∀ y ∈ S, ∃ r, ι r = z ∧ ι' r ∈ B.roots y := by
    intro y hy
    obtain ⟨x, e, s⟩ := hs y hy
    have e' : D.ρ x = D.ρ g := by
      rw [MonoidHom.eq_iff, ker]
      exact (proj_eq ..).mp e
    rw [← e'] at hz
    obtain ⟨u, eu, eu'⟩ := spec x y s
    have hzA : z ∈ u.map ι := eu.symm ▸ roots_sub sub x hz
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hzA
    exact ⟨r, rfl, eu' ▸ Multiset.mem_map.mpr ⟨r, hr, rfl⟩⟩
  -- Thus z comes from an algebraic number that must even give a root at identity!
  obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr (show S ≠ ∅ by rintro rfl; simp at hd)
  obtain ⟨r, rfl, -⟩ := hit w hw
  have hr : ι' r ∈ B.roots 1 := by
    refine zClosure_minimal ?_ (closed_root (tensorGenerated_iff.mp b) _) hd
    intro y hy
    obtain ⟨t, e, ht⟩ := hit y hy
    exact ι.injective e ▸ ht
  rw [B.roots_one_group, Multiset.mem_replicate] at hr
  rw [ι'.injective (hr.2.trans (map_one _).symm), map_one]

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
variable [CompactSpace P] [TotallyDisconnectedSpace P]
variable [TopologicalSpace k] [IsTopologicalRing k] [T1Space k]
variable [TopologicalSpace l] [IsTopologicalRing l] [T1Space l]
variable {f : P →* Gl n k} {j : P →* Gl m l} {S : Set P}

-- Every open patch through a g mapping to the identity component maps
-- Zariski-close to identity. Persists on a dense set by continuity.
omit [IsAlgClosed l] in
private lemma patch (c : Continuous j) (d : Dense S) {U : Set P} (o : IsOpen U)
    {g : P} (hg : g ∈ U) (e : pi l j g = 1) :
    1 ∈ zClosure l (lift l j '' (U ∩ S)) := by
  rw [zClosure_subtype, Set.mem_preimage, Set.image_image]
  change _ ∈ zClosure l (j '' (U ∩ S))
  refine zClosure_minimal ?_ zClosed_zClosure (component_cover j o hg (by rw [map_one, e]))
  rintro _ ⟨p, hp, rfl⟩
  have hin := o.inter_closure ⟨hp, d p⟩
  have cl : IsClosed (j ⁻¹' zClosure l (j '' (U ∩ S))) := zClosed_zClosure.isClosed.preimage c
  refine closure_minimal ?_ cl hin
  intro x hx
  exact subset_zClosure ⟨x, hx, rfl⟩

private lemma inclusion [CharZero k] (cf : Continuous f) (cj : Continuous j) (d : Dense S)
    (spec : ∀ g ∈ S, SameRoots ι ι'
      ((taut (envelope k f)).roots (lift k f g))
      ((taut (envelope l j)).roots (lift l j g))) :
    (pi l j).ker ≤ (pi k f).ker := by
  intro g eg
  have o := fibers_open (k := k) f cf {pi k f g}
  have hd := patch cj d o (g := g) rfl eg
  change proj k _ (lift k f g) = 1
  apply identity (ι := ι) (ι' := ι') zClosed_zClosureGroup hd
  rintro _ ⟨h, ⟨e, s⟩, rfl⟩
  exact ⟨_, Eq.symm e, spec h s⟩

/-- Independence of the component kernel from a dense matching of spectra. -/
lemma ker_pi_eq [CharZero k] [CharZero l]
    (cf : Continuous f) (cj : Continuous j) (d : Dense S)
    (spec : ∀ g ∈ S, SameRoots ι ι'
      ((taut (envelope k f)).roots (lift k f g))
      ((taut (envelope l j)).roots (lift l j g))) :
    (pi k f).ker = (pi l j).ker :=
  le_antisymm (inclusion cj cf d fun g h => (spec g h).symm) (inclusion cf cj d spec)

end OAI.NumberTheory.Langlands.WeightMonodromy.Buoy
