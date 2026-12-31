module

public import OAI.NumberTheory.Langlands.MatricesLocalization
public import OAI.NumberTheory.Langlands.AG.Op.Carve
public import OAI.NumberTheory.Langlands.AG.Op.Vanish
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.Diagonals
import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint
import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-! # Separation of fixed points -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} 


variable {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]

omit [ZeroCast R p] [PerfectRing R p] in
lemma diag_le {L M : Fin n → Lat p 1 R}
    (h : Lat.diag L ≤ Lat.diag M) : L ≤ M := by
  intro i v hv
  let x := fun j => if j = i then v 0 else 0
  have e : (fun _ : Fin 1 => x i) = v := by
    funext t; fin_cases t; simp [x]
  have m : x ∈ (Lat.diag L).sub := by
    intro j
    by_cases hj : j = i
    · subst j; rwa [e]
    · simpa only [x, ite_eq_right hj] using! (L j).sub.zero_mem
  rw [← e]
  exact h m i

lemma strict_shift (q : PrimeSpectrum R) (x : Lat p 1 R) :
    StrictAnti (shrinkBy · x) := by
  intro i j h
  have : shrinkBy 1 (shrinkBy i x) < shrinkBy i x := by
    set y := shrinkBy i x
    refine lt_of_le_of_ne (shrinkBy_one_le _) (fun e => ?_)
    have d : y.Down 1 y := Lat.down_full.mpr e.symm
    have c : y.Down 0 y := Lat.down_zero.mpr rfl
    exact Nat.noConfusion ((d.hasRank.rank q).symm.trans (c.hasRank.rank q))
  exact lt_of_le_of_lt (shrinkBy_anti x (show 1 + i ≤ j by omega)) (by beta_reduce; rwa [shrinkBy_add])


variable [Finite E] {W : Space k}

public lemma split_separation (x : W ⟶ torus p k n E) (w : W.Pt)
    {c d : E → Fin n → ℤ} (h : x ≫ splitMap p k c = x ≫ splitMap p k d) :
    c = d := by
  obtain ⟨B,_,v,q⟩ : ∃ (B : CommAlgCat.{0} k) (_ : PerfectRing B p),
      Nonempty (W B) ∧ Nonempty (PrimeSpectrum B) := by
    cases w with
    | point A u q =>
      obtain ⟨B,_,f,hf⟩ := exists_perfect_homeomorph p A
      exact ⟨B,‹_›,⟨W.map f u⟩, (hf.surjective q).nonempty⟩
  obtain ⟨L,e⟩ := Lats.pt_bijective.2 (x.app v.some)
  have g := congrArg (·.app v.some) h
  rw [comp_app,comp_app,← e,splitMap_pt,splitMap_pt] at g
  funext i j
  have f := congrFun (Lats.pt_bijective.1 g) i
  exact (strict_shift q.some (L (i,j))).injective
    (le_antisymm (diag_le (show Lat.diag _ ≤ Lat.diag _ from f.le) j) (diag_le f.ge j))


variable {u : List (Step n E)} {a b : Idxs u}

public lemma chain_separation (x : W ⟶ torus p k n E) (w : W.Pt)
    (h : x ≫ fixedChain p k a = x ≫ fixedChain p k b) :
    a = b :=
  Idxs.depth_injective (funext fun i => split_separation x w (by
    rw [← fixedChain_vertex, ← fixedChain_vertex,
      ← Category.assoc,h,Category.assoc]))

variable [ChowBM k] [Biv (Space k)] [BMLaws (Space k)] [CycleAPI k]
variable (p k) in
public lemma site_apart (hne : a ≠ b) : Op.Apart (site p k a) (site p k b) := by
  intro _ x rx e
  apply Op.subsingleton_empty rx
  intro w
  apply hne
  apply chain_separation x w
  exact congrArg (· ≫ pb.fst ..) e

end OAI.NumberTheory.Langlands.LatticeModifications.Fix
