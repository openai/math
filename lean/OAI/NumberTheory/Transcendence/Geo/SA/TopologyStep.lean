module

public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import OAI.NumberTheory.Transcendence.Geo.SA.Triangulate

/-! # Good covers and neighborhoods from triangulation

Proof of `SATopology`. In the order-complex format of
`Cut.triangulation`, a space is cut out by a set A of vertices:
the greatest vertex in the support (positive coordinates) must be
in A.

* For stars of vertices in A we get a good cover. Intersections contract
  to the barycenter of the prescribed vertices.
* A subspace specified by a vertex set B has an open neighborhood
  given by the union of B-stars. Deform it into that subspace, retaining
  B-coordinates and renormalizing to define the endpoint.

Both homotopies are by straight lines, preserving support before the
endpoint.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo
namespace Cut

open Set Topology
open scoped unitInterval

variable {k : Set ℝ} {V : Type} [Fintype V]

local notation "D" => barycentricSimplex V

variable {Y : Type} [TopologicalSpace Y] [SACoord Y]

/-- Normalize nonzero nonnegative vector into simplex. -/
lemma normalize {g : Y → V → ℝ} (cg : Continuous g) (hg : SA k g)
    (hn : ∀ y i, 0 ≤ g y i) (hp : ∀ y, ∃ i, 0 < g y i) :
    ∃ f : Y → D, Continuous f ∧ SA k f ∧ ∀ y, face (f y) = {i | 0 < g y i} := by
  have pos (y) : 0 < ∑ i, g y i := by
    obtain ⟨i,h⟩ := hp y
    exact Finset.sum_pos' (fun _ _ => hn ..) ⟨i,Finset.mem_univ _,h⟩
  let f (y) : D :=
    ⟨fun i => g y i / ∑ j, g y j, fun i => div_nonneg (hn ..) (pos y).le,
      (Finset.sum_div ..).symm.trans (div_self (pos y).ne')⟩
  refine ⟨f, Continuous.subtype_mk (continuous_pi fun i => ((continuous_apply i).comp cg).div
    (by fun_prop) (fun y => (pos y).ne')) _, SA.subtype_iff.mpr ?_,
    fun y => Set.ext fun _ => div_pos_iff_of_pos_right (pos y)⟩
  change SA k (fun y i => g y i / ∑ j, g y j)
  sadef

lemma center (k : Set ℝ) {s : Set V} (hs : s.Nonempty) : ∃ c : D, SA.Const k c ∧ face c = s := by
  classical
  obtain ⟨i,hi⟩ := hs
  obtain ⟨f,_,hf,e⟩ := normalize (k := k) (g := fun (_ : Unit) j => if j ∈ s then 1 else 0)
    continuous_const (by sadef) (by intros; split <;> simp) (fun _ => ⟨i, by simp [hi]⟩)
  exact ⟨f (), by sadef, by rw [e]; ext j; by_cases h : j ∈ s <;> simp [h]⟩

lemma project {g : Y → D} (cg : Continuous g) (hg : SA k g)
    {s : Set V} (hp : ∀ y, ∃ i ∈ s, i ∈ face (g y)) :
    ∃ f : Y → D, Continuous f ∧ SA k f ∧ ∀ y, face (f y) ⊆ face (g y) ∩ s := by
  classical
  obtain ⟨f,cf,hf,e⟩ := normalize (k := k)
    (g := fun y i => if i ∈ s then (g y).val i else 0) (by
      apply continuous_pi
      intro i
      split
      · exact (continuous_apply i).comp cg.subtype_val
      · exact continuous_const)
    (by sadef)
    (by intro y i; split; exact (g y).property.1 i; exact le_rfl) (fun y => by
      obtain ⟨i,hi,h⟩ := hp y
      exact ⟨i, by rw [ite_eq_left hi]; exact h⟩)
  refine ⟨f,cf,hf,fun y => ?_⟩
  rw [e]
  intro i h
  rw [mem_ofPred] at h
  split at h
  · exact ⟨h,by assumption⟩
  · exact h.false.elim

def mix (t : I) (v w : D) : D :=
  ⟨(1 - (t : ℝ)) • v.val + (t : ℝ) • w.val,
    BarycentricSimplex.convex V v.property w.property
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel ..)⟩

lemma mix_zero (v w : D) : mix 0 v w = v := Subtype.ext (by simp [mix])
lemma mix_one (v w : D) : mix 1 v w = w := Subtype.ext (by simp [mix])

lemma mix_face {t : I} (ht : t ≠ 1) {v w : D} (h : face w ⊆ face v) :
    face (mix t v w) = face v := by
  have hp : 0 < 1 - (t : ℝ) := sub_pos.mpr ((le_one_I t).lt_of_ne ht)
  ext i
  change 0 < (1 - (t : ℝ)) * v.val i + (t : ℝ) * w.val i ↔ 0 < v.val i
  refine ⟨fun hi => ?_,fun hi => add_pos_of_pos_of_nonneg (mul_pos hp hi)
    (mul_nonneg t.property.1 (w.property.1 i))⟩
  contrapose! hi
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hp.le hi)
    (mul_nonpos_of_nonneg_of_nonpos t.property.1 (le_of_not_gt fun h' => hi.not_gt (h h')))

variable [PartialOrder V] {K A B : Set V}

lemma face_transfer {v w : D} (hv : v ∈ region K A) (h : face w = face v) :
    w ∈ region K A := by unfold region; rw [mem_ofPred, h]; exact hv

lemma face_mem {v w : D} (hv : v ∈ region K A)
    (h : face w ⊆ face v) (hb : face w ⊆ B) : w ∈ region K B := by
  have ne : (face w).Nonempty := by
    by_contra hn
    have : ∑ i, w.val i ≤ 0 :=
      Finset.sum_nonpos fun i _ => le_of_not_gt fun h => hn ⟨i,h⟩
    rw [w.property.2] at this
    exact not_le_of_gt zero_lt_one this
  have hc := hv.1.mono h
  obtain ⟨i,hi⟩ := (face w).toFinite.exists_maximal ne
  exact ⟨hc,h.trans hv.2.1,i,hb hi.1,hi.1,fun _ hj =>
    (hc.total hj hi.1).elim id (hi.2 hj)⟩

variable {X : Type} [TopologicalSpace X] [SACoord X]
    {f : X → barycentricSimplex V} (ee : IsEmbedding f) (hf : SA k f) (hr : range f = region K A)

omit [TopologicalSpace X] [SACoord X] in
include hr in
lemma region_of (x : X) : f x ∈ region K A := hr ▸ mem_range_self x

omit [PartialOrder V] [TopologicalSpace X] in
lemma sa_of [SAObject k X] (inj : Function.Injective f) (hf : SA k f)
    {Z : Type} [SACoord Z] {g : Z → X}
    (h : SA k (fun z => f (g z))) : SA k g :=
  SA.of_iff (fun z x => f (g z) = f x) (h.pre_fst.eq (hf.comp SA.self.snd))
    fun _ _ => inj.eq_iff.symm

variable [SASpace k X]

include ee hf hr

/-- Move in a face-invariant subset toward targets therein,
lying in the closed simplex of the start point. -/
lemma move {U : Set X} (stable : ∀ x y, face (f x) = face (f y) → y ∈ U → x ∈ U)
    {g : U → D} (cg : Continuous g) (hg : SA k g)
    (target : ∀ u, face (g u) ⊆ face (f u) ∧ g u ∈ f '' U) :
    ∃ H : I × U → U, Continuous H ∧ SA k H ∧
      (∀ u, H (0,u) = u) ∧ (∀ u, f (H (1,u)).val = g u) ∧
      (∀ t, t ≠ 1 → ∀ u, face (f (H (t,u)).val) = face (f u.val)) := by
  let h (p : I × U) := mix p.1 (f p.2) (g p.2)
  have mem (p) : h p ∈ f '' U := by
    rcases p with ⟨t,u⟩
    change mix t (f u) (g u) ∈ f '' U
    by_cases ht : t = 1
    · rw [ht, mix_one]; exact (target u).2
    have e := mix_face ht (target u).1
    obtain ⟨x,hx⟩ := hr.symm ▸ face_transfer (region_of hr u) e
    exact ⟨x,stable x u (by rw [hx,e]) u.property,hx⟩
  choose F hF eq using mem
  have cf := ee.continuous
  have cF : Continuous F :=
    ee.continuous_iff.mpr (by rw [show f ∘ F = h from funext eq]; unfold h mix; fun_prop)
  have sF : SA k F := sa_of ee.injective hf (by rw [funext eq]; unfold h mix; sadef)
  exact ⟨fun p => ⟨F p,hF p⟩, cF.subtype_mk _, SA.subtype_iff.mpr sF,
    fun u => Subtype.ext (ee.injective ((eq _).trans (mix_zero ..))),
    fun u => (eq _).trans (mix_one ..),
    fun t ht u => (congrArg face (eq _)).trans (mix_face ht (target u).1)⟩

lemma contract {s : Set V} (hs : s ⊆ A) (ne : s.Nonempty) {U : Set X}
    (mem : ∀ x, x ∈ U ↔ s ⊆ face (f x)) (nu : U.Nonempty) :
    SA.Contractible k U := by
  obtain ⟨c,hc,ec⟩ := center k ne
  have st x y (e : face (f x) = face (f y)) : y ∈ U → x ∈ U := by
    rw [mem,mem,e]; exact id
  obtain ⟨x,hx⟩ := nu
  have rc : c ∈ region K A :=
    face_mem (region_of hr x) (ec.symm ▸ (mem x).mp hx) (ec.symm ▸ hs)
  obtain ⟨y,hy⟩ := hr.symm ▸ rc
  have sy : SA.Const k y := sa_of ee.injective hf (hc.congr fun _ => hy.symm)
  have uy : y ∈ U := (mem y).mpr (by rw [hy,ec])
  obtain ⟨H,ch,sh,h0,h1,_⟩ := move ee hf hr st continuous_const (SA.const hc)
    (fun u => ⟨ec.symm ▸ (mem u).mp u.property,y,uy,hy⟩)
  exact ⟨⟨y,uy⟩,H,SA.subtype_iff.mpr sy,sh,ch,h0,
    fun u => Subtype.ext (ee.injective ((h1 u).trans hy.symm))⟩

omit hf hr [PartialOrder V] [SACoord X] [SASpace k X] in
lemma star_open (i : V) : IsOpen {x | i ∈ face (f x)} :=
  isOpen_lt continuous_const ((continuous_apply i).comp ee.continuous.subtype_val)

lemma cover : ∃ (n : ℕ) (U : Fin n → Set X), SA.GoodCover k U := by
  let e := (Finite.equivFin A).symm
  refine ⟨_,fun i => {x | (e i).val ∈ face (f x)},?_,fun _ => star_open ee _,?_,?_⟩
  · intro x
    obtain ⟨i,hi,h⟩ := (region_of hr x).2.2
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    exact ⟨j, show (e j).val ∈ face (f x) by rw [hj]; exact h.1⟩
  · exact fun i => SA.zero.lt (hf.val.app _)
  · intro s ne
    apply contract ee hf hr (s := (fun i => (e i).val) '' s)
      (image_subset_iff.mpr fun i _ => (e i).property) (ne.to_set.image _)
    intro x
    rw [mem_iInter₂, image_subset_iff]; rfl

lemma neighborhood {s : Set X} (hs : f '' s = region K B) :
    ∃ (U : Set X) (h : s ⊆ U), IsOpen U ∧ SA k (· ∈ U) ∧
      ∃ e : ContinuousMap.HomotopyEquiv s U, ⇑e = Set.inclusion h := by
  let U := {x | ∃ i ∈ B, i ∈ face (f x)}
  have mem x : f x ∈ region K B ↔ x ∈ s := by rw [← hs, ee.injective.mem_set_image]
  have sub : s ⊆ U := by
    intro x hx
    obtain ⟨i,hi,h⟩ := ((mem x).mpr hx).2.2
    exact ⟨i,hi,h.1⟩
  have st x y (e : face (f x) = face (f y)) : y ∈ U → x ∈ U :=
    fun ⟨i,hi,h⟩ => ⟨i,hi,e.symm ▸ h⟩
  refine ⟨U,sub,?_,?_,?_⟩
  · rw [show U = ⋃ i ∈ B, {x | i ∈ face (f x)} by ext; simp [U]]
    exact isOpen_biUnion fun i _ => star_open ee i
  · change SA k (fun x => ∃ i ∈ B, 0 < (f x).val i)
    sadef

  obtain ⟨g,cg,hg,e⟩ := project (s := B) (ee.continuous.comp continuous_subtype_val)
    (hf.restrict U) (fun u => u.property)
  have rg u : g u ∈ region K B :=
    face_mem (region_of hr u) ((e u).trans inter_subset_left) ((e u).trans inter_subset_right)
  obtain ⟨H,ch,_,h0,h1,he⟩ := move ee hf hr st cg hg fun u =>
    ⟨(e u).trans inter_subset_left,image_mono sub (hs.symm ▸ rg u)⟩
  have back u : (H (1,u)).val ∈ s := by rw [← mem,h1]; exact rg u
  let i : C(s,U) := ⟨inclusion sub,continuous_inclusion sub⟩
  have stay t x : (H (t,i x)).val ∈ s := by
    by_cases h : t = 1
    · rw [h]; exact back _
    exact (mem _).mp (face_transfer ((mem x).mpr x.property) (he t h (i x)))
  let r : C(U,s) := ⟨fun u => ⟨_,back u⟩, by fun_prop⟩
  refine ⟨⟨i,r,?_,?_⟩,rfl⟩
  · symm
    exact ⟨⟨⟨fun p => ⟨_,stay p.1 p.2⟩, by fun_prop⟩,
      fun x => Subtype.ext (congrArg (fun u : U => u.val) (h0 (i x))), fun _ => rfl⟩⟩
  · exact .symm ⟨⟨⟨H,ch⟩,h0,fun _ => rfl⟩⟩

end Cut

public theorem SATopology.assemblyStep [SA.QE] : SATopology where
  exists_good_cover k X _ _ _ := by
    obtain ⟨_,_,_,_,_,ee,hf,⟨_,hr⟩,_⟩ := Cut.triangulation (k := k)
      (fun _ : Unit => Set.univ (α := X)) (fun _ => SA.prop_const)
    exact Cut.cover ee hf hr
  neighborhood {k X} _ _ _ {s} hs := by
    obtain ⟨_,_,_,_,_,ee,hf,⟨_,hr⟩,h⟩ := Cut.triangulation (fun _ : Unit => s) (fun _ => hs)
    obtain ⟨_,hb⟩ := h ()
    exact Cut.neighborhood ee hf hr hb

end OAI.NumberTheory.Transcendence.Geo
