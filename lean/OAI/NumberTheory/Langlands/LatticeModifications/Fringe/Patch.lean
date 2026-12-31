module

public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.NumberTheory.Langlands.AG.QC.Sec
import OAI.NumberTheory.Langlands.AG.FpqcDesc

/-!
# Gluing sections by charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC _root_.CategoryTheory

variable {k : Type} [Field k] {X : Space k}

variable {A : CommAlgCat.{0} k} {M : QC X}

private theorem map_eq (c : Chart X) (m : M.obj c.x) {x : X A}
    {φ ψ : c.A ⟶ A} (e : X.map φ c.x = x) (d : X.map ψ c.x = x) :
    M.map φ e m = M.map ψ d m := by
  cases c.isChart.map_injective (e.trans d.symm)
  rfl

private theorem agree (i j : Chart X) (m : M.obj i.x) (n : M.obj j.x)
    (onChart : ∀ c : Chart X, ∀ φ (e : X.map φ i.x = c.x) ψ (d : X.map ψ j.x = c.x),
      M.map φ e m = M.map ψ d n)
    (x : X A) (φ) (e : X.map φ i.x = x) (ψ) (d : X.map ψ j.x = x) :
    M.map φ e m = M.map ψ d n := by
  let Y := pb i.ι j.ι
  let f : Y ⟶ X := pb.fst _ _ ≫ i.ι
  have op : OpenImm f := (j.openImm.pb_fst i.ι).comp i.openImm
  have : IsScheme Y := (j.openImm.pb_fst i.ι).scheme
  let y : Y A := ⟨(φ,ψ), e.trans d.symm⟩
  refine eq_of_fLocal ((Chart.joint.fpqc y).mono ?_)
  rintro B v ⟨c,g,h⟩
  let b : Chart X := ⟨_, f.app c.x, op.isChart_iff.mpr c.isChart⟩
  change c.A ⟶ B at g
  change Y.map g c.x = _ at h
  have hb : X.map g b.x = X.map v x := by
    change X.map g (f.app c.x) = _
    rw [← f.naturality, h, f.naturality]
    exact congrArg _ e
  have H := congrArg (M.map g hb)
    (onChart b c.x.val.1 rfl c.x.val.2 c.x.property.symm)
  rw [M.map_map, M.map_map]
  erw [M.map_map, M.map_map] at H
  exact (map_eq i m _ _).trans (H.trans (map_eq j n _ _))

/-- Glue chart representatives if agreeing on overlap charts. -/
theorem patch {I : Type*} (c : I → Chart X) (cover : ∀ p, ∃ i, p ∈ (c i).range)
    (m : ∀ i, M.obj (c i).x)
    (matchup : ∀ (i j) (a : Chart X), ∀ φ (e : X.map φ (c i).x = a.x)
      ψ (d : X.map ψ (c j).x = a.x), M.map φ e (m i) = M.map ψ d (m j)) :
    ∃ s : M.Sec, ∀ ⦃A⦄ (i) (x : X A) φ (e : X.map φ (c i).x = x),
      s.eval x = M.map φ e (m i) := by
  let R {A} (x : X A) (v : M.obj x) :=
    ∃ i φ, ∃ e : X.map φ (c i).x = x, v = M.map φ e (m i)
  refine Exists.imp ?_ (QC.exists_sec (@R) ?_ ?_ ?_)
  · exact fun s h _ i x φ e => h x ⟨i,φ,e,rfl⟩
  · rintro A B x y φ e v ⟨i,g,h,rfl⟩
    exact ⟨i,_,_,M.map_map ..⟩
  · rintro A x v w ⟨i,g,h,rfl⟩ ⟨j,f,e,rfl⟩
    exact agree _ _ _ _ (matchup i j) x g h f e
  · have joint : ZarJoint (fun i => (c i).ι) := by
      refine .of_open (fun i => (c i).openImm) ?_
      simpa only [Chart.range_ptMap] using cover
    intro A x
    refine (joint.fpqc x).mono ?_
    rintro B φ ⟨i,g,h⟩
    exact ⟨_,i,g,h,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
