module

public import OAI.NumberTheory.Langlands.LatticeModifications.CastProof.Board
import OAI.NumberTheory.Langlands.AG.Space.PointValues

/-!
# Terminal boards
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.CastProof
open _root_.CategoryTheory AG Space Fix Comb _root_.OAI.NumberTheory.Langlands.Witt
variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X Y : Space k}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {a : X ⟶ torus p k n E} {D F : E → Fin n → ℤ} {u v : List (Step n E)} {s : Step n E}
  {f : Y ⟶ X}

namespace Board
section
variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]

private lemma shrink_lt (L : Lat p 1 K) : shrinkBy 1 L < L := by
  apply lt_of_le_not_ge (shrinkBy_one_le _)
  intro h
  have z (x : L.Red) : x = 0 := by
    obtain ⟨x, rfl⟩ := L.surjective_red x
    exact (L.red_zero_shrink _).mpr (h x.property)
  have : Subsingleton L.Red := ⟨fun x y => (z x).trans (z y).symm⟩
  exact one_ne_zero (L.rank_red.finrank.symm.trans Module.finrank_zero_of_subsingleton)

private lemma depth (L : Lat p 1 K) : StrictAnti (shrinkBy · L) := by
  intro i j h
  refine lt_of_le_of_lt (shrinkBy_anti L (by omega : 1+i ≤ j)) ?_
  dsimp only
  rw [shrinkBy_add]
  exact shrink_lt _

omit [ZeroCast K p] [PerfectRing K p] in
private lemma column (L : Fin n → Lat p 1 K) (i : Fin n) (x : Lat.Vec p 1 K) :
    Pi.single i (x 0) ∈ (Lat.diag L).sub ↔ x ∈ (L i).sub := by
  rw [Lat.mem_diag]
  have e : (fun _ => (Pi.single i (x 0) : Lat.Vec p n K) i) = x := by funext j; fin_cases j; simp
  refine ⟨fun h => e ▸ h i, fun h j => ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · rwa [e]
  · rw [Pi.single_eq_of_ne ne]
    exact (L j).sub.zero_mem

lemma split_injective (L : Lines p n E K) :
    Function.Injective (fun D => split D L) := by
  intro D F h
  funext e i
  apply (depth (L (e, i))).injective
  change twistLines D L (e, i) = twistLines F L (e, i)
  apply Lat.ext
  ext x
  refine (column (fun j => twistLines D L (e, j)) i x).symm.trans (Iff.trans ?_
    (column (fun j => twistLines F L (e, j)) i x))
  rw [show Lat.diag _ = Lat.diag _ from congrFun h e]

end

lemma clear (b : Board a D D [] [] f) : PerfectEquiv p f := by
  intro A _
  refine ⟨fun y z e => b.inj e ?_ ?_, fun x => ?_⟩
  · rw [Path.eq_nil (b.c y), Path.eq_nil (b.c z), b.csrc, b.csrc, e]
  · rw [Path.eq_nil (b.d y), Path.eq_nil (b.d z), b.dsrc, b.dsrc, e]
  · obtain ⟨y, hy, -⟩ := b.surj x (Path.nil _ _) (Path.nil _ _) rfl rfl rfl
    exact ⟨y, hy⟩

lemma barren (b : Board a D F [] [] f) (h : D ≠ F) : IsEmpty Y.Pt := by
  constructor
  intro t
  obtain ⟨K, _, _, _, _, y, -⟩ := pointPerfect p t
  have e := b.tgt y
  rw [Path.tgt_nil, Path.tgt_nil, b.csrc, b.dsrc] at e
  exact h (split_injective (K := K) (lines a (f.app y)) e)

end Board
end OAI.NumberTheory.Langlands.LatticeModifications.CastProof
