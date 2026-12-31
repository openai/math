module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Pastry
public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp
public import OAI.NumberTheory.Langlands.AG.EStamp.SharpChart
public import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-! # Specialization -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

open _root_.CategoryTheory AG Space Rive
variable {k : Type} [Field k] {X Y : Node k}
  {A B : Space k} {G : GD A} {H : GD B}
  {a : X.space ⟶ A} {b : Y.space ⟶ B} {J : GD.Map X.gd G a} {I : GD.Map Y.gd H b}

/-- Good geometry on a total space. -/
structure Mold (j : GD.Map X.gd G a) : Prop where
  cart : j.Cart
  closed : ClosedImm a
  dense : Dense (Set.range (ptMap a))ᶜ
  chart : Charted A
  airy : G.Airy
  flat : Flat G.src

namespace Mold

open Langlands

variable (x : Mold J) (y : Mold I)

@[implicit_reducible] def total : Node k :=
  ⟨_,G,ptMap a '' X.cap,x.closed.pt.isClosedMap _ X.closed,x.cart.image X.stable⟩

lemma yard : Yard x.total := ⟨x.chart,x.airy,x.flat⟩

include x in
lemma pre : ptMap a ⁻¹' (ptMap a '' X.cap) = X.cap :=
  Set.preimage_image_eq _ x.closed.pt.injective

def spec : Map X x.total := ⟨_,J,x.pre.subset⟩

lemma strict : x.spec.Strict := x.pre

lemma ff : x.spec.map.FF := by
  intro D z w t e
  obtain ⟨l,lt,lz⟩ := x.cart.sq.exists_app _ _ e.src
  have lw : X.gd.tgt.app l = w := by
    apply (Space.mono_iff_injective _).mp x.closed.mono D
    rw [← J.tgt,lt]
    exact e.tgt
  exact ⟨l,⟨⟨lz,lw⟩,lt⟩,fun _ e => x.cart.sq.app_ext (e.2.trans lt.symm) (e.1.src.trans lz.symm)⟩

lemma range : x.total.cap ⊆ Set.range (ptMap a) := Set.image_subset_range _ _

lemma sub {u : Map Y X} {v : B ⟶ A} {V : GD.Map H G v}
    (sq : Nonempty (GD.Transform (I.trans V) (u.map.trans J)))
    (proper : ptMap v ⁻¹' Set.range (ptMap a) ⊆ Set.range (ptMap b)) :
    ptMap v ⁻¹' x.total.cap ⊆ y.total.cap := by
  intro z h
  obtain ⟨z,rfl⟩ := proper (x.range h)
  have k : z ∈ ptMap (u.f ≫ a) ⁻¹' x.total.cap := by
    rw [← sq.some.preimage x.total.stable,Set.mem_preimage,ptMap_comp]
    exact h
  rw [Set.mem_preimage,ptMap_comp] at k
  exact ⟨_,u.sub (x.pre.subset k),rfl⟩


include x in
lemma sharp [ChartedAPI k] [CartierAPI] {d : EStamp G}
    (h : d.supp ⊆ Set.range (ptMap a)) : d.Sharp :=
  EStamp.sharpChart x.chart (x.dense.mono (Set.compl_subset_compl.mpr h))

end Mold
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

open _root_.CategoryTheory AG Space Node Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

namespace Site
variable [C.Flourishes]
variable (i : C.Site)

abbrev shore := Set.range (ptMap i.Q.M.spIncl)

lemma coast : i.shore = i.Q.M.param.sec.zeroSet := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun p => ?_) ?_
  · induction p with
    | point A x p =>
      rw [ptMap_point]
      exact QC.Sec.mem_zeroSet _ (i.Q.M.param_sp x) _
  · rw [← VDivR.supp_scalar i.healthy.good.toRegular]
    exact C.battalion.sees i (VDivR.eff_scalar _)

lemma dry : Dense i.shoreᶜ := by rw [i.coast]; exact i.healthy.good.dense

lemma beach {d : EStamp i.Q.M.gd} (a : d.Vertical i.Q.M.param) : d.supp ⊆ i.shore := by
  rw [← a.supp i.healthy.good.toRegular,i.coast]
  exact a.effective.subset i.healthy.good.toRegular

lemma vertical {d : EStamp i.Q.M.gd} (a : d.supp ⊆ i.shore) :
    d.Vertical i.Q.M.param := by
  intro A x u
  by_contra h
  obtain ⟨m,p,f⟩ := Ideal.exists_le_maximal _ h
  let z : PrimeSpectrum A := ⟨m,p.isPrime⟩
  have k : point x z ∈ d.supp := by rw [EStamp.supp,QIdeal.good,compl_compl]; exact f
  rw [i.coast] at a
  exact i.Q.M.param.sec.zeroSet_subset (a k)
    ⟨_,x,z,rfl,LinearMap.id,fun g => p.ne_top (m.eq_top_of_isUnit_mem g u)⟩

variable {i}

lemma back (v : j.Q.M.Map i.Q.M) : ptMap v.map ⁻¹' i.shore ⊆ j.shore := by
  rw [i.coast,j.coast]
  intro p
  induction p using Pt.inductionField with | point K x =>
    rw [Set.mem_preimage,ptMap_point, QC.Sec.zeroSet_field,QC.Sec.zeroSet_field]
    change (i.Q.M.param.val (v.map.app x) : K) = 0 → _
    rw [v.param_eq x]
    exact fun h => by
      change (j.Q.M.param.val x : K) = 0
      by_contra e
      exact pow_ne_zero _ e h

end Site


variable (C) in
class Ovens : Prop where
  pan (i : C.Site) : Mold (X := i.view) i.Q.M.gdSp
  lift {i j : C.Site} (f : C.Road i j) : ∃ v : j.Q.M.Map i.Q.M, f.ref = v.transplant

variable [Ovens C]

abbrev Site.pan (i : C.Site) := Ovens.pan i
abbrev Site.total (i : C.Site) := i.pan.total
abbrev Site.spec (i : C.Site) := i.pan.spec


lemma Site.fromTotal (x : i.view.K) : i.w.FromTotal x ↔ ∃ y, i.spec.kPull y = x :=
  ⟨fun ⟨_,y,e⟩ => ⟨y,e⟩,fun ⟨y,e⟩ => ⟨i.pan.pre.subset,y,e⟩⟩

namespace Road
variable (f : C.Road i j)

abbrev lift := (Ovens.lift f).choose

lemma real : f.ref = f.lift.transplant := (Ovens.lift f).choose_spec

variable [C.Flourishes]

lemma hot :
    Nonempty (GD.Transform (j.Q.M.gdSp.trans f.lift.gdMap) (f.eye.map.trans i.Q.M.gdSp)) := by
  change Nonempty (GD.Transform _ (f.ref.map.trans i.Q.M.gdSp))
  rw [f.real]
  exact ⟨.ofEq f.lift.comm.symm f.lift.comm_arr.symm⟩

def oven : Node.Map j.total i.total :=
  ⟨_,f.lift.gdMap,i.pan.sub j.pan f.hot (Site.back f.lift)⟩

lemma heat : (j.spec.trans f.oven).Agrees (f.eye.trans i.spec) := f.hot

lemma heats (x : i.total.K) : j.spec.kPull (f.oven.kPull x) = f.eye.kPull (i.spec.kPull x) := by
  rw [← Node.Map.kPull_trans,f.heat.kPull_eq,Node.Map.kPull_trans]

lemma wards : ptMap f.oven.f ⁻¹' i.shore ⊆ j.shore := Site.back f.lift

end Road
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
