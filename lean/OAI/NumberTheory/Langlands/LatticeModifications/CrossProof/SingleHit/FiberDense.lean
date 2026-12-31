module

public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.Space.PointValues
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! # A subset hitting each curve fiber in at most a point -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.CrossProof

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {f : X ⟶ Y}

variable (p) in
def SingleHit (f : X ⟶ Y) (s : Set X.Pt) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]
  (x y : X (CommAlgCat.of k K)), point x ⊥ ∈ s → point y ⊥ ∈ s →
    f.app x = f.app y → x = y

variable {s : Set X.Pt}

omit [Fact p.Prime] [ZeroCast k p] in
lemma SingleHit.base {X' Y' : Space k} {a : X' ⟶ X} {b : Y' ⟶ Y} {f' : X' ⟶ Y'}
    (h : SingleHit p f s) (sq : IsPullback a f' f b) :
    SingleHit p f' (ptMap a ⁻¹' s) := by
  intro K _ _ _ _ x y hx hy e
  rw [Set.mem_preimage, ptMap_point] at hx hy
  exact sq.app_ext (h K _ _ hx hy (by rw [sq.w_app, sq.w_app, e])) e

lemma SingleHit.inj (h : SingleHit p f s) : Set.InjOn (ptMap f) s := by
  intro x hx y hy e
  obtain ⟨a, rfl, rfl⟩ := (pb.isPullback ..).exists_pt x y e
  obtain ⟨K, _, _, _, _, b, rfl⟩ := pointPerfect p a
  rw [ptMap_point] at hx hy
  rw [ptMap_point, ptMap_point, h K _ _ hx hy ((pb.isPullback ..).w_app b)]

private lemma SingleHit.pure [Subsingleton Y.Pt] (h : SingleHit p f s) (hc : IsClosed s)
    (d : PureDim X 1) : Dense sᶜ := by
  intro x
  by_contra out
  have hx : x ∈ s := by_contra fun hx => out (subset_closure hx)
  have hm : IsMin x := by
    intro y e
    have hy : y ∈ s := by_contra fun hy =>
      out (closure_mono (Set.singleton_subset_iff.mpr hy) (pt_le_iff.mp e))
    exact (h.inj hx hy (Subsingleton.elim ..)).le
  have hz := dimCl_eq_zero (x := x) |>.mpr (fun y e =>
    (h.inj (closure_minimal (Set.singleton_subset_iff.mpr hx) hc (pt_le_iff.mp e))
      hx (Subsingleton.elim ..)).le)
  simpa [hz] using d x hm

lemma SingleHit.dense (h : SingleHit p f s) (hc : IsClosed s)
    (d : FibersPureDim f 1) : Dense sᶜ := by
  intro x
  obtain ⟨K, _, _, _, _, y, e⟩ := pointPerfect p (ptMap f x)
  let R := CommAlgCat.of k K
  have : Subsingleton (Spec R).Pt :=
    ⟨fun a b => (ptSpec R).injective (show (ptSpec R) a = (ptSpec R) b from
      (@Subsingleton.elim (PrimeSpectrum K) _ _ _))⟩
  have sq := pb.isPullback f (ofPoint y)
  obtain ⟨z, rfl, _⟩ := sq.exists_pt x ((ptSpec R).symm ⊥) (by
    rw [ptMap_ofPoint, Homeomorph.apply_symm_apply, e])
  exact map_mem_closure (continuous_ptMap _) ((h.base sq).pure
    (hc.preimage (continuous_ptMap _)) (d (Field.toIsField K) sq) z) (fun _ a => a)

end OAI.NumberTheory.Langlands.LatticeModifications.CrossProof
