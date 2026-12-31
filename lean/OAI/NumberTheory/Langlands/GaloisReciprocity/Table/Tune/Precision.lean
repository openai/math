module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Winner
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bandstand
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.HighControl

/-!
# Pinning winners under the shear
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] [Nontrivial R] {Q : Quest t R}
  (a : Tune Q)

attribute [local instance] rowIndex

variable (i : ℕ) (v : Q.Row)

lemma hold :
    Tendsto (fun n => rdist ((a.cmd i v).run n (a.winner i)) (a.winner i)) atTop (𝓝 0) := by
  let := Fintype.ofFinite R
  exact high_fixed (a.primePair i) (fun p => Q.c p (-1)) (sectionOf Q.c)
    (fun _ _ e => e) (a.pass i) (fun u => Equiv.addRight (u • v)) (a.shift i v)
    (a.δp i) (a.won_prize i)

omit [Nontrivial R] in
def strongPass (w) := (a.pass_strong i w).choose

omit [Nontrivial R] in
lemma sf_pass (w) : (a.d i).sf (a.strongPass i w) = a.pass i w :=
  (a.pass_strong i w).choose_spec

lemma sway (u w) :
    Sways (a.cmd i v) (sectionOf Q.c u) (a.strongPass i w) (a.strongPass i (w+u • v)) := by
  apply Glides.sways
  rw [sf_pass,sf_pass]
  exact a.shift ..

omit [Nontrivial R] in
def tol := price (a.T+1) (a.c.q i)

omit [Nontrivial R] in
lemma zoom_tol : a.zoom.Null a.tol := a.zoom_price (lt_add_one _)

/-- Shear precision. -/
structure Tight (n : ℕ) : Prop where
  hold : rdist ((a.cmd i v).run n (a.winner i)) (a.winner i) ≤ a.tol i
  carry (u w) (b : Bout (a.d i).toDesk (sectionOf Q.c u)) :
    rdist ((a.cmd i v).act n b.ctrl (b.zone (a.strongPass i w)))
      (b.zone (a.strongPass i (w + u • v))) ≤ a.tol i

lemma tight_exists : ∃ n, a.Tight i v n := by
  have p : 0 < a.tol i := price_pos ..
  obtain ⟨n,h,c⟩ := (((a.hold i v).eventually (ge_mem_nhds p)).and
    (eventually_all.mpr fun u => eventually_all.mpr fun w => a.sway i v u w _ p)).exists
  exact ⟨_,h,c⟩

def slot := (a.tight_exists i v).choose

lemma tight : a.Tight i v (a.slot i v) := (a.tight_exists i v).choose_spec

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
