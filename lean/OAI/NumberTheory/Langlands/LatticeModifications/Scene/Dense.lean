module

public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Crop
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.AbelBipro

/-! # Density criterion with finite padding -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene

section pad

open scoped Ac

private lemma split {C : Ac} (h : C.IsAbelian) {I : Type} [Fintype I]
    {r : I → C} (p : ∀ i j, Mor (r i) (r j))
    (hp : ∀ i j, ∑ k, p i k ≫ₐ p k j = p i j) :
    ∃ (x : C) (u : ∀ i, Mor (r i) x) (v : ∀ i, Mor x (r i)),
      ∑ i, v i ≫ₐ u i = aid _ ∧ ∀ i j, u i ≫ₐ v j = p i j := by
  let m := bipro.matrix (fun j i => p i j)
  have id : m ≫ₐ m = m := by simp only [m, bipro.matrix_seq, hp]
  obtain ⟨_,x,_,_,u,v,_,e,hu,hv⟩ := h m
  have id' : v ≫ₐ u = aid _ := hv.ker.cancel (hu.coker.cancel (by
    simpa only [← e, Mor.seq_assoc, Mor.aid_seq] using id))
  refine ⟨x, fun i => bipro.incl r i ≫ₐ u, fun i => v ≫ₐ bipro.proj r i,
    (bipro.via v u).symm.trans id', fun i j => ?_⟩
  rw [Mor.seq_assoc, ← Mor.seq_assoc u, e]
  exact bipro.entry_matrix (fun j i => p i j) j i

end pad

open CategoryTheory DG Graph.Rep.Pad

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}

private lemma splits (t : A.Tiny m) (n : ℕ) (r : Fin n → A.seed.Obj) :
    Splits (fun i => (A.gen m).obj (r i)) := by
  obtain ⟨z,_,q⟩ := t _ r (show (0:ℝ) < 1/2 by norm_num)
  let P := (A.sec m).P.price z
  let y (i) : P.heart (-(1/2)) :=
    ⟨(A.gen m).obj (r i), by rw [show -(1/2:ℝ)+1 = 1/2 by norm_num]; exact q i⟩
  intro p hp
  obtain ⟨x,u,v,h,e⟩ := split (P.heart_isAbelian _) (r := y)
    (fun i j => .heart (p i j)) hp
  exact ⟨x.1, ⟨fun i => (u i).unheart, fun i => (v i).unheart, h⟩, e⟩

theorem dense_of_pad [SealLaw] {G : Graph} {f : G.Map A.seed}
    (h : A.Ready) (t : A.Tiny m) (r : (A.gen m).Padded f) :
    A.Dense m f := by
  have k := h.crop m f
  have := (k.shows (tube_nonempty L).choose_spec).reflectsIsomorphisms
  have t' := t.pre f h
  obtain ⟨Z,⟨c⟩,⟨d⟩⟩ := r.complete _ _ k.gen.some (t'.faithful k.shows) (splits t')
  exact (h.pre f).iso_of_split h f k _ c d

end OAI.NumberTheory.Langlands.LatticeModifications.Scene
