module

public import OAI.NumberTheory.Langlands.AG.GD.Cart
public import OAI.NumberTheory.Langlands.AG.GD.Fresh
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-!
Topological orbits.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


variable {k : Type} [Field k] {X : Space k}

def Reach (G : GD X) (x y : X.Pt) : Prop :=
  ∃ a : G.arr.Pt, ptMap G.src a = x ∧ ptMap G.tgt a = y

namespace Reach

open Langlands

variable {G : GD X} {x y z : X.Pt}

lemma refl : Reach G x x :=
  ⟨ptMap G.id x,
    by rw [← ptMap_comp, show G.id ≫ G.src = 𝟙 _ by ext; simp, ptMap_id],
    by rw [← ptMap_comp, show G.id ≫ G.tgt = 𝟙 _ by ext; simp, ptMap_id]⟩

lemma symm (h : Reach G x y) : Reach G y x := by
  obtain ⟨a,rfl,rfl⟩ := h
  exact ⟨ptMap G.inv a,
    by rw [← ptMap_comp, show G.inv ≫ G.src = G.tgt by ext; simp],
    by rw [← ptMap_comp, show G.inv ≫ G.tgt = G.src by ext; simp]⟩

lemma trans (h : Reach G x y) (i : Reach G y z) : Reach G x z := by
  let p : pb G.tgt G.src ⟶ G.arr :=
    { app := fun w => G.comp _ _ w.property
      naturality := by intros; rw [GD.map_comp]; rfl }
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,e,rfl⟩ := i
  obtain ⟨r,rfl,rfl⟩ := (pb.isPullback G.tgt G.src).exists_pt a b e.symm
  have s : p ≫ G.src = pb.fst .. ≫ G.src := by ext; exact G.src_comp ..
  have t : p ≫ G.tgt = pb.snd .. ≫ G.tgt := by ext; exact G.tgt_comp ..
  exact ⟨ptMap p r, by rw [← ptMap_comp,s,ptMap_comp], by rw [← ptMap_comp,t,ptMap_comp]⟩

lemma stable : G.Stable {y | Reach G x y} :=
  fun a =>
    let r : Reach G (ptMap G.src a) (ptMap G.tgt a) := ⟨a,rfl,rfl⟩
    ⟨fun h => trans h r, fun h => trans h r.symm⟩

lemma edge [ChartDimAPI k] [IsAlgClosed k]
    (hx : Charted X) (f : G.Airy)
    {y z : X (.of k k)} (h : Reach G (ratPt y) (ratPt z)) : ∃ a, G.Edge a y z := by
  obtain ⟨b,u,v⟩ := h
  obtain ⟨a,s,t⟩ := (f.arr hx).1.exists_ratPt
    (((hx.isClosed_ratPt y).preimage (continuous_ptMap G.src)).inter
    ((hx.isClosed_ratPt z).preimage (continuous_ptMap G.tgt))).isLocallyClosed ⟨b,u,v⟩
  exact ⟨a, hx.ratPt_injective (by rw [← ptMap_ratPt]; exact s),
    hx.ratPt_injective (by rw [← ptMap_ratPt]; exact t)⟩

end Reach

lemma stable_closure {G : GD X} (hx : Charted X) (f : G.Airy) {s : Set X.Pt}
    (h : G.Stable s) : G.Stable (closure s) := by
  have k : ptMap G.src ⁻¹' closure s ⊆ ptMap G.tgt ⁻¹' closure s := by
    rw [(f.arr hx).2.preimage_closure_eq_closure_preimage (continuous_ptMap _)]
    exact closure_minimal (fun a ha => subset_closure ((h a).mp ha))
      (isClosed_closure.preimage (continuous_ptMap _))
  exact fun a => ⟨fun g => k g, fun g => by
    have e : Reach G (ptMap G.src a) (ptMap G.tgt a) := ⟨a,rfl,rfl⟩
    obtain ⟨b,r,s⟩ := e.symm
    rw [← r] at g
    rw [← s]
    exact k g⟩

variable [ChartDimAPI k]

lemma top_orbit (hx : Charted X) {G : GD X} (f : G.Fresh)
    (x : X (.of k k)) :
    ∃ z, Reach G (ratPt x) z ∧ IsGenericPoint z (closure {y | Reach G (ratPt x) y}) := by
  have r := f.irred_src hx (isIrreducible_singleton (x := ratPt x))
  have := (f.arr hx).1.quasiSober
  have gen := r.isGenericPoint_genericPoint ((hx.isClosed_ratPt x).preimage (continuous_ptMap _))
  have e : {y | Reach G (ratPt x) y} = ptMap G.tgt '' (ptMap G.src ⁻¹' {ratPt x}) := rfl
  rw [e]
  exact ⟨_,⟨_,gen.mem,rfl⟩,gen.image (continuous_ptMap _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
