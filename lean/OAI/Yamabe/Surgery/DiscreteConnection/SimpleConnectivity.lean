module

public import OAI.Yamabe.Surgery.DiscreteConnection.HorizontalSections
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Subpath
import Mathlib.Topology.Connected.LocallyPathConnected

namespace OAI

/-!
# Detecting simple connectivity by flat connections

Construct the flat connection of the universal cover, in terms of path
classes. Local parallel transport is unambiguous on simply connected opens.
If such a connection admits a global section, any two paths with the same
endpoints are homotopic.
-/

noncomputable section
open Set Filter Path.Homotopic.Quotient
open scoped Topology unitInterval

namespace Yamabe.Surgery.DiscreteConnection.Monodromy

variable {X : Type} [TopologicalSpace X] {x y z : X}

section
variable [PathConnectedSpace X] (b : X)

private def rootPath (x : X) : Path.Homotopic.Quotient b x :=
  Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath b x)

private abbrev wtGroup := (FundamentalGroup X b)ᵐᵒᵖ

/-- Path weight in (opposite) fundamental group; faithful by definition. -/
private def wt (p : Path x y) : wtGroup b :=
  MulOpposite.op ((rootPath b x).trans
    ((Path.Homotopic.Quotient.mk p).trans (rootPath b y).symm))

private theorem wt_refl (x : X) : wt b (.refl x) = 1 := by
  unfold wt
  rw [mk_refl, refl_trans, trans_symm]
  rfl

private theorem wt_trans (p : Path x y) (q : Path y z) :
    wt b (p.trans q) = wt b p * wt b q := by
  unfold wt
  rw [mk_trans]
  suffices ∀ (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z),
      (rootPath b x).trans ((p.trans q).trans (rootPath b z).symm) =
        ((rootPath b x).trans (p.trans (rootPath b y).symm)).trans
          ((rootPath b y).trans (q.trans (rootPath b z).symm)) from
    congrArg MulOpposite.op (this _ _)
  intro p q
  rw [trans_assoc p q, trans_assoc (rootPath b x), trans_assoc p (rootPath b y).symm,
    ← trans_assoc (rootPath b y).symm, symm_trans, refl_trans]

private theorem wt_eq {p q : Path x y} : wt b p = wt b q ↔ p.Homotopic q := by
  rw [← Path.Homotopic.Quotient.eq]
  constructor
  · let read (w : wtGroup b) :=
      ((rootPath b x).symm.trans (show Path.Homotopic.Quotient b b from w.unop)).trans (rootPath b y)
    have aux (p : Path x y) : read (wt b p) = Path.Homotopic.Quotient.mk p := by
      change (((rootPath b x).symm.trans
        ((rootPath b x).trans ((Path.Homotopic.Quotient.mk p).trans (rootPath b y).symm))).trans
          (rootPath b y)) = _
      rw [← trans_assoc, symm_trans, refl_trans, trans_assoc, symm_trans, trans_refl]
    intro h
    rw [← aux, ← aux, h]
  · intro h
    unfold wt
    rw [h]

end

variable [PathConnectedSpace X] (b : X)

private theorem wt_local {s : Set X} (hs : IsSimplyConnected s) :
    ∃ F : X → wtGroup b,
      ∀ {x y} (p : Path x y), range p ⊆ s → F x * wt b p = F y := by
  classical
  have := hs.simplyConnectedSpace
  obtain ⟨a,ha⟩ := hs.nonempty
  let q (x : X) (hx : x ∈ s) : Path (⟨a,ha⟩ : s) ⟨x,hx⟩ :=
    PathConnectedSpace.somePath _ _
  let i : C(s,X) := ⟨_,continuous_subtype_val⟩
  refine ⟨fun x => if hx : x ∈ s then wt b ((q x hx).map i.continuous) else 1, ?_⟩
  intro x y p hp
  have hx : x ∈ s := hp ⟨0,p.source⟩
  have hy : y ∈ s := hp ⟨1,p.target⟩
  let r : Path (⟨x,hx⟩ : s) ⟨y,hy⟩ := {
    toFun := fun t => ⟨p t,hp (mem_range_self _)⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target
  }
  have e := (SimplyConnectedSpace.paths_homotopic ((q x hx).trans r) (q y hy)).map i
  rw [Path.map_trans] at e
  dsimp only
  rw [dite_eq_left hx,dite_eq_left hy, ← wt_trans]
  exact (wt_eq b).mpr e

private theorem flat_exists
    (hb : ∀ x : X, ∀ t ∈ 𝓝 x, ∃ s ∈ 𝓝 x, s ⊆ t ∧ IsSimplyConnected s) :
    ∃ A : X → X → wtGroup b, Flat A univ ∧
      ∀ x, ∃ s ∈ 𝓝 x, ∀ {y} (p : Path x y), range p ⊆ s → A x y = wt b p := by
  choose s hs _ hsc using fun x => hb x univ univ_mem
  choose F hF using fun x => wt_local b (hsc x)
  let A (x y : X) := (F x x)⁻¹ * F x y
  have hA (x : X) {y} (p : Path x y) (hp : range p ⊆ s x) :
      A x y = wt b p := by
    unfold A
    rw [← hF x p hp, inv_mul_cancel_left]
  refine ⟨A, ?_, fun x => ⟨s x, hs x, hA x⟩⟩
  intro z _
  refine ⟨interior (s z), mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.mpr (hs z)),
    F z, fun x hx => ?_⟩
  obtain ⟨u,hu,sub,hsc⟩ := hb x (s z ∩ s x) (inter_mem (mem_interior_iff_mem_nhds.mp hx) (hs x))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hu] with y hy
  have j := hsc.isPathConnected.joinedIn x (mem_of_mem_nhds hu) y hy
  have hp : range j.somePath ⊆ s z ∩ s x := by
    rintro _ ⟨t,rfl⟩
    exact sub (j.somePath_mem t)
  rw [hA x j.somePath (hp.trans inter_subset_right)]
  exact hF z _ (hp.trans inter_subset_left)

private theorem wt_horizontal {A : X → X → wtGroup b}
    (hA : ∀ x, ∃ s ∈ 𝓝 x, ∀ {y} (p : Path x y), range p ⊆ s → A x y = wt b p)
    (p : Path x y) :
    Horizontal (pull A p) univ (fun i => wt b (p.subpath 0 i)) := by
  intro i _
  rw [nhdsWithin_univ]
  obtain ⟨s,hs,he⟩ := hA (p i)
  obtain ⟨a,c,hi,hn,sub⟩ := exists_Icc_mem_subset_of_mem_nhds (p.continuous.continuousAt hs)
  filter_upwards [hn] with j hj
  have hp : range (p.subpath i j) ⊆ s := by
    rw [Path.range_subpath]
    exact image_subset_iff.mpr ((uIcc_subset_Icc hi hj).trans sub)
  rw [pull, he _ hp, ← wt_trans]
  exact (wt_eq b).mpr ⟨Path.Homotopy.subpathTransSubpath ..⟩

private theorem wt_cast (p : Path x y) {x' y'} (hx : x' = x) (hy : y' = y) :
    wt b (p.cast hx hy) = wt b p := by
  cases hx; cases hy; rfl

omit [PathConnectedSpace X] in
public theorem simply [ConnectedSpace X]
    (hb : ∀ x : X, ∀ t ∈ 𝓝 x, ∃ s ∈ 𝓝 x, s ⊆ t ∧ IsSimplyConnected s)
    (hall : ∀ (G : Type) [Group G] (A : X → X → G),
      Flat A univ → ∃ p, Horizontal A univ p) :
    SimplyConnectedSpace X := by
  have : LocallyPathConnectedSpace X := by
    refine ⟨fun x => ⟨fun {t} => ⟨fun ht => ?_, ?_⟩⟩⟩
    · obtain ⟨s,hs,sub,h⟩ := hb x t ht
      exact ⟨s, ⟨hs,h.isPathConnected⟩, sub⟩
    · rintro ⟨s,hs,sub⟩
      exact mem_of_superset hs.1 sub
  have : PathConnectedSpace X := by apply PathConnectedSpace.of_locallyPathConnectedSpace
  refine simply_connected_iff_paths_homotopic'.mpr ⟨this, ?_⟩
  intro x y p q
  obtain ⟨A,h,hA⟩ := flat_exists x hb
  obtain ⟨f,hf⟩ := hall _ A h
  have e (r : Path x y) : f x * wt x r = f y := by
    have h1 := (wt_horizontal x hA r).const_mul (f x)
    have h2 := hf.pull (u := univ) r.continuous.continuousOn (fun _ _ => trivial)
    have e0 : f x * wt x (r.subpath 0 0) = (f ∘ r) 0 := by
      rw [Path.subpath_self, wt_refl, mul_one, Function.comp_apply, r.source]
    have e1 := h1.eqOn h2 isPreconnected_univ (mem_univ 0) e0 (mem_univ 1)
    simpa only [Path.subpath_zero_one, wt_cast, Function.comp_apply, r.target] using e1
  exact (wt_eq x).mp (mul_left_cancel ((e p).trans (e q).symm))

end Yamabe.Surgery.DiscreteConnection.Monodromy

end

end OAI
