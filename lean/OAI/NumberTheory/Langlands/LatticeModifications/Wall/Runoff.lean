module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.GD.Stable

/-!
Stable closed runoff.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open Langlands.AG Space


variable {k : Type} [Field k] {X Y : Space k}
variable {f : Y ⟶ X} {G : GD X}

lemma stable_pass {v : Set Y.Pt} (s : (G.restrict f).Stable v)
    (a : G.arr.Pt) (x y : Y.Pt) (e : ptMap G.src a = ptMap f x) (g : ptMap G.tgt a = ptMap f y) :
    x ∈ v ↔ y ∈ v := by
  let t := pb.fst G.src f ≫ G.tgt
  let r : pb t f ⟶ (G.restrict f).arr :=
    { app := fun z => ⟨z.val.1.val.2,z.val.2,z.val.1.val.1,z.val.1.2,z.2⟩
      naturality := by intros; rfl }
  obtain ⟨w,rfl,rfl⟩ := (pb.isPullback G.src f).exists_pt a x e
  rw [← ptMap_comp] at g
  obtain ⟨z,rfl,rfl⟩ := (pb.isPullback t f).exists_pt w y g
  have h := s (ptMap r z)
  rw [← ptMap_comp,← ptMap_comp] at h
  rw [← ptMap_comp]
  exact h

lemma stable_rain {v : Set Y.Pt} (s : (G.restrict f).Stable v)
    (surj : Function.Surjective (ptMap f)) :
    ∃ u, G.Stable u ∧ v = ptMap f ⁻¹' u := by
  let u := ptMap f '' v
  have e (y) : y ∈ v ↔ ptMap f y ∈ u := by
    refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
    rintro ⟨x,hx,w⟩
    refine (stable_pass s (ptMap G.id (ptMap f x)) x y ?_ ?_).mp hx
    · rw [← ptMap_comp, show G.id ≫ G.src = 𝟙 _ by ext; simp,ptMap_id]
    · rw [← ptMap_comp, show G.id ≫ G.tgt = 𝟙 _ by ext; simp,ptMap_id,w]
  refine ⟨u, fun a => ?_, Set.ext e⟩
  obtain ⟨x,hx⟩ := surj (ptMap G.src a)
  obtain ⟨y,hy⟩ := surj (ptMap G.tgt a)
  rw [← hx, ← hy, ← e, ← e]
  exact stable_pass s a x y hx.symm hy.symm

def bound (v : Set X.Pt) (n : ℤ) : Prop := ∀ x ∈ v, iDim x ≤ n

lemma bound.dimSet_le [ChartDimAPI k] {v : Set X.Pt} {n : ℤ} (h : bound v n)
    (hx : Charted X) : dimSet v ≤ dimBound n := by
  obtain ⟨m,hm⟩ := hx.exists_dimLE
  refine dimSet_le_iff.mpr fun x a => ?_
  exact ((hm.hasDim_iff ..).mpr rfl).le.trans (dimBound_mono (h x a))

variable [ChowBM k] [Biv (Space k)] {α : Op f} {d : ℤ}
namespace Course

lemma closed_rain (c : Course α d) {v : Set Y.Pt} (hv : IsClosed v)
    (s : (G.restrict f).Stable v) :
    ∃ u, IsClosed u ∧ G.Stable u ∧ v = ptMap f ⁻¹' u := by
  obtain ⟨u,w,rfl⟩ := stable_rain s c.surj
  exact ⟨u, (c.breeze.isOpenMap.isQuotientMap (continuous_ptMap f)
    c.surj).isClosed_preimage.mp hv, w, rfl⟩

lemma bound_preimage [ChartDimAPI k] (c : Course α d) (hx : Charted X)
    {u : Set X.Pt} {n m : ℤ} (e : m = n+d) :
    bound (ptMap f ⁻¹' u) m ↔ bound u n := by
  constructor
  · intro h x w
    obtain ⟨y,rfl,a⟩ := c.top_lift hx x
    have := h y w
    omega
  · intro h y w
    have := h (ptMap f y) w; have := c.top_le hx y; omega

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
