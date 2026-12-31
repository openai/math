module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.SitePolicy

/-!
# Clipping a rational fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace WildSpring
open Wall AG VDivR
variable {R : Roster} {S : Shape R} {B : Bunker S}

lemma max_zero_mem (p : B.Policy) (i : B.I) {d : B.Fee i} (hd : RealCoeff.Rational d) :
    (fun x => max (B.fee i d x) 0) ∈ B.costs := by
  obtain ⟨n, hn⟩ := (p.day i).rows.some.bounded hd
  have nn (m : ℕ) : Eff (m • scalar (B.M i).param) := by
    induction m with
    | zero => rw [zero_smul]; exact eff_zero
    | succ m ih => rw [succ_nsmul]; exact ih.add (eff_scalar _)
  obtain ⟨j,f,hf,c,l,r,-,hl,hr,h1,h2,hd⟩ :=
    p.split i (nn n) hn
  have disj : Disjoint (supp l) (supp r) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨z,rfl⟩ := (p.day j).sees hl hz
    exact Set.disjoint_left.mp hd (show z ∈ (B.M j).supp l from hz) hz'
  have e : f.fee d = l-r := by
    rw [map_sub,h1,sub_eq_iff_eq_add] at h2
    apply eq_sub_of_add_eq'
    exact add_left_cancel ((add_assoc ..).symm.trans h2.symm)
  suffices B.fee j l = fun x => max (B.fee i d x) 0 from
    this ▸ B.fee_mem j l
  rw [← Bunker.fee_move hf d,e]
  funext x
  change x.eval j l = max (x.eval j (l-r)) 0
  rw [map_sub]
  rcases (x.gauge j).apart hl hr disj with h|h
  · rw [h, max_eq_right <| sub_nonpos.mpr ((x.gauge j).nonneg hr.effective)]
  · rw [h, sub_zero, max_eq_left <| (x.gauge j).nonneg hl.effective]

end WildSpring
end OAI.NumberTheory.Langlands.LatticeModifications
