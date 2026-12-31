module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Slice
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Wick

/-!
# Fuel for split unipotent subgroups
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support
open AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

variable {A G : Space k} [Gr G] {H N : Subgroup G.BasePts}
variable {s t : Set X.BasePts}

abbrev rod (k : Type) [Field k] := AffSpace (pt k) Unit

/-- Basic geometry of affine space. -/
class Box (k : Type) [Field k] : Prop where
  qp (ι : Type) [Finite ι] : QP (AffSpace (pt k) ι)
  ir (ι : Type) [Finite ι] :
    IsIrreducible (Set.univ : Set (AffSpace (pt k) ι).BasePts)
  wt_plane (ι : Type) [Finite ι] :
    wt (Set.univ : Set (AffSpace (pt k) ι).BasePts) = (Nat.card ι : ℤ)

variable [BM (Space k)] [Fog k]

lemma Box.good [Box k] (ι : Type) [Finite ι] : Good (AffSpace (pt k) ι) :=
  letI := Box.qp (k := k) ι
  Fog.qp _

omit [BM (Space k)] [Fog k] in
lemma rod_size [Box k] : Thin (Set.univ : Set (rod k).BasePts) 1 := by
  unfold Thin rod
  rw [Box.wt_plane]
  simp

open Filter
namespace Play

open Langlands

variable (a : Play G X)

private def same (H N : Subgroup G.BasePts) : Set X.BasePts :=
  {x | a.orbit H x = a.orbit N x}

omit [BM (Space k)] [Fog k] in
private lemma stays_same : a.Stays H (a.same H N) := by
  intro g h x e
  have m : a.act g x ∈ a.orbit H x := ⟨g, h, rfl⟩
  exact (a.orbit_fix m).trans (e.trans (a.orbit_fix (e.subset m)).symm)

variable [Good G] [Good X]

private lemma same_c (h : Nice H) (n : Nice N) (le : N ≤ H) :
    IsConstructible (a.same H N) := by
  let bad := a.linked H Set.univ \ a.linked N Set.univ
  have q : a.same H N = (prod.fst.app '' bad)ᶜ := by
    ext x
    constructor
    · rintro e ⟨p, ⟨m, b⟩, rfl⟩
      exact b ⟨trivial, e.subset m.2⟩
    · intro g
      exact Set.Subset.antisymm (fun y hy => by_contra fun b =>
        g ⟨duo x y, ⟨⟨trivial, hy⟩, fun k => b k.2⟩, rfl⟩) (a.orbit_le le x)
  rw [q]
  exact (c_image _ ((a.linked_c h isOpen_univ.cstr).sdiff
    (a.linked_c n isOpen_univ.cstr))).compl

private lemma split_case (h : Nice H) (n : Nice N) (le : N ≤ H)
    (st : a.Stays H s) (i : IsIrreducible s) :
    ∃ u, IsOpen u ∧ a.Stays H u ∧ (s ∩ u).Nonempty ∧
      (s ∩ u ⊆ a.same H N ∨ s ∩ u ⊆ (a.same H N)ᶜ) := by
  have aux (v) (stable : a.Stays H v) (w : v ∈ wide s) :
      ∃ u, IsOpen u ∧ a.Stays H u ∧ (s ∩ u).Nonempty ∧ s ∩ u ⊆ v := by
    obtain ⟨u, j, o, e⟩ := wide_open w
    obtain ⟨x, hx, p⟩ := hit i.1 j
    exact ⟨_, a.open_sat o, a.stable_sat, ⟨x, hx, a.into p⟩,
      st.saturate u ▸ stable.inward (fun x h => e x h)⟩
  rcases wide_cstr i.2 (a.same_c h n le) with w|w
  · obtain ⟨_, g, k, n, p⟩ := aux _ a.stays_same w
    exact ⟨_, g, k, n, .inl p⟩
  · obtain ⟨_, g, k, n, p⟩ := aux _ a.stays_same.compl w
    exact ⟨_, g, k, n, .inr p⟩

variable [Box k]

private lemma modest (h : Nice H) (r : Stride H N (rod k)) {x}
    (hx : x ∉ a.same H N) : r.Modest a x := by
  have := Box.good (k := k) Unit
  let A := rod k
  let stab := {g ∈ (H : Set G.BasePts) | a.act g x = x}
  have cl := ((a.orbit_poly x).sub.eq (Pol.const x) h.lc).lc h.lc
  let I := r.q '' stab
  have ci : IsConstructible I :=
    (r.reg.mono (fun _ (h : _ ∈ stab) => h.1)).image cl
  let i := Box.ir (k := k) Unit
  refine curve_thin i.2 rod_size ?_
  intro dense
  obtain ⟨u, w, o, k⟩ := wide_open (dense_wide i.2 ci (Set.subset_univ _) dense)
  obtain ⟨y, -, hy⟩ := hit i.1 w
  apply hx
  refine Set.Subset.antisymm ?_ (a.orbit_le r.le x)
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨y', e⟩ := (r.tr_bij hg).2 y
  obtain ⟨z, -, p, q⟩ := i.2 _ _ o (o.preimage (r.tr_pol hg).continuous)
    ⟨y, trivial, hy⟩ ⟨y', trivial, show r.tr g y' ∈ u from e.symm ▸ hy⟩
  obtain ⟨b, ⟨hb, bx⟩, rfl⟩ := k z ⟨trivial, p⟩
  obtain ⟨c, ⟨hc, cx⟩, f⟩ := k _ ⟨trivial, q⟩
  refine ⟨_, (r.rel' (H.mul_mem hg hb) hc).mp ((r.tr_q hg hb).symm.trans f.symm), ?_⟩
  have cx' : a.act c⁻¹ x = x := (congrArg _ cx).symm.trans (a.inv c x)
  simp only [a.mul, cx', bx]

end Play

namespace Splits

variable [Good G] [Box k]

lemma nice (s : Splits H) (c : IsClosed (H : Set G.BasePts)) : Nice H := by
  have := Box.good (k := k) Unit
  induction s with
  | bot =>
    refine ⟨c, ?_⟩
    rw [Subgroup.coe_bot]
    exact isPreirreducible_singleton
  | step r _ ih =>
    exact r.nice (Box.ir Unit).2 c (ih (r.closed c))

end Splits

namespace Play

variable [Good G] [Good X] [Box k] (F : Fuel k) (a : Play G X)

/-- Orbits have weight at least m. -/
def Large (H : Subgroup G.BasePts) (s : Set X.BasePts) (m : ℤ) :=
  ∀ x ∈ s, ↑m ≤ wt (a.orbit H x)

theorem split_hot [Sight k] (b : Splits H)
    (c : IsClosed (H : Set G.BasePts)) (st : a.Stays H s)
    (lc : IsLocallyClosed s) {m} (bound : a.Large H s m) (i : ℤ) :
    Hot F s m i := by
  have := Box.good (k := k) Unit
  have := Box.qp (k := k) Unit
  induction b generalizing s m i with
  | bot =>
    rcases s.eq_empty_or_nonempty with e|⟨x, hx⟩
    · exact e ▸ Hot.empty ..
    refine Hot.mono lc ?_ (Hot.zero lc F i)
    have k := bound _ hx
    simp [orbit, a.one, wt_singleton] at k
    exact k
  | @step H N r b ih =>
    have cn := r.closed c
    have n := b.nice cn
    have h := r.nice (Box.ir Unit).2 c n
    refine a.strata h s (fun z => Hot F z m i)
      (.empty ..)
      (fun _ _ l _ _ p _ => Hot.excise l p) ?_ s (fun _ h => h) lc st
    intro t le l z j
    obtain ⟨u, o, f, g, p⟩ := a.split_case h n r.le z j
    have zu := z.inter f
    have lu := l.inter o.isLocallyClosed
    rcases p with p|p
    · refine ⟨u, o, f, g, ih cn (zu.sub r.le) lu ?_ _⟩
      intro x hx
      rw [← (show a.orbit H x = _ from p hx)]
      exact bound x (le hx.1)
    have jt : IsIrreducible (t ∩ u) := by
      refine ⟨g, ?_⟩
      rintro v w ov ow ⟨x, ⟨hx, xu⟩, xv⟩ ⟨y, ⟨hy, yu⟩, yw⟩
      obtain ⟨p, hp, ⟨pu, pv⟩, pw⟩ :=
        j.2 _ _ (o.inter ov) ow ⟨x, hx, xu, xv⟩ ⟨y, hy, yw⟩
      exact ⟨p, ⟨hp, pu⟩, pv, pw⟩
    obtain ⟨v, ov, fv, gv, ⟨w⟩⟩ :=
      r.slice a h n (Fog.hull _) zu lu jt (fun _ hx => a.modest h r (p hx))
    refine ⟨u ∩ v, o.inter ov, f.inter fv, ?_⟩
    rw [← Set.inter_assoc]
    refine ⟨gv, Hot.via (cross_lc isOpen_univ.isLocallyClosed w.lc') w.lc
      (r.push_pol a).sub w.maps w.pushes ?_⟩
    have lower : a.Large N w.patch (m-1) :=
      fun x hx => r.orbit_bound a n rod_size (bound x (le (w.le hx).1.1))
    simpa using
      (Hot.affine w.lc' Unit).mpr (ih cn w.stay w.lc' lower (i-1))

end OAI.NumberTheory.Langlands.LatticeModifications.Support.Play
