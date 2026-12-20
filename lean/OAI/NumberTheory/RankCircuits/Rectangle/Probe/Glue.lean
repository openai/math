module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Mesh
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.ScalarHit

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

namespace Mesh
variable (g : Mesh p)

def shell (p : Nat.Primes) : Band := ⟨1,p.val,zero_lt_one,prime_gt p⟩

lemma hit_shell {w : World S p α} {E : Frame S} {f : α → Ainf p} {k : ℕ} {h : ℝ}
    (hit : ∀ i, w.Hit (bandLabel E (g.cell i) k) 0 h f) :
    w.Hit (bandLabel E (shell p) k) 0 h f := by
  have deep (n : ℕ) (hn : n ≤ g.N) {U : Set E.M} (cell : IsCell U)
      (radial : U ⊆ strip 1 (g.pt n)) (b : ℝ) (d : ∀ q ∈ U, b ≤ 0 + q.fst*h) :
      W.Deep k b (w.M.wact.e E U (w.x.wval f)) := by
    induction n generalizing U with
    | zero =>
      have e : U = ∅ := by
        rw [Nat.cast_zero,g.pt_zero] at radial
        exact Set.eq_empty_of_forall_notMem fun q h => lt_asymm (radial h).1 (radial h).2

      rw [e,Action.empty]
      exact W.deep_zero
    | succ n ih =>
      have ne := (g.pt_pos n).ne'
      rw [← w.M.wact.hcut E cell ne]
      rw [Nat.cast_succ] at radial
      exact W.Deep.add
        (ih (by omega) (cell.inter (E.below_cell ne))
          (fun _ m => ⟨(radial m.1).1,m.2⟩) (fun _ m => d _ m.1))
        (hit ⟨n,hn⟩ _ (cell.inter (E.above_cell ne))
          (fun _ m => ⟨m.2,(radial m.1).2⟩) b (fun _ m => d _ m.1))
  exact fun _ cell sub => deep g.N le_rfl cell (by rw [g.pt_N]; exact sub)

end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
